//! The shell around the stripped monitor on the NUCLEO-H563ZI. It owns the clocks, the ADC, TIM1's
//! PWM, USART3 (the ST-LINK's virtual COM port) and the user button. Everything here is tested, not
//! proved; only the `monitor`, `trip` and `status` crates come from the proved source.
//!
//! Two modes, chosen by the first byte from the host:
//! - Replay (`C`, then `S`...): the host sends a configuration and then samples, and gets each step's
//!   actions back. This is the MCU leg of the differential.
//! - Physical (`P`): the shell samples the ADC at a fixed rate, drives PWM from each step, sends the
//!   status frames, and takes a press of the user button as the reset command.
//!
//! The wire format is in ../vectors/README.md.

#![no_std]
#![no_main]

use cortex_m::peripheral::DWT;
use cortex_m_rt::entry;
use embassy_stm32::adc::{Adc, AdcChannel, SampleTime};
use embassy_stm32::gpio::{Input, Level, Output, OutputType, Pull, Speed};
use embassy_stm32::time::hz;
use embassy_stm32::timer::low_level::CountingMode;
use embassy_stm32::timer::simple_pwm::{PwmPin, SimplePwm};
use embassy_stm32::usart::{self, Uart};
use embassy_stm32::{pac, Config};

/// Configuration of the physical mode: midscale offset, 12.5 mA per count, 20 A.
const BOARD_OFFSET: u16 = 2048;
const BOARD_GAIN: u16 = 3200;
const BOARD_I_MAX: u32 = 20_000;
/// The control rate of the physical mode.
const STEP_HZ: u32 = 10_000;
const PWM_HZ: u32 = 20_000;

#[entry]
fn main() -> ! {
    let p = embassy_stm32::init(Config::default());
    let sys_hz = embassy_stm32::rcc::clocks(&p.RCC).sys.to_hertz().unwrap().0;
    let mut core = cortex_m::Peripherals::take().unwrap();
    core.DCB.enable_trace();
    core.DWT.enable_cycle_counter();

    // Pins, from UM3115: TIM1_CH1 on PE9 (CN10 pin 4, D6), the ADC input PA0 (CN10 pin 29, D32),
    // the marker PG0 (CN9 pin 29, D65), USART3 on PD8/PD9 to the ST-LINK's VCP, and B1 on PC13.
    // TIM1 channel 1 starts disabled, so the output is inactive from here on (SR-040).
    let mut pwm = SimplePwm::new(
        p.TIM1,
        Some(PwmPin::new(p.PE9, OutputType::PushPull)),
        None,
        None,
        None,
        hz(PWM_HZ),
        CountingMode::EdgeAlignedUp,
    );
    let mut channel = pwm.ch1();
    channel.set_duty_cycle_percent(50);
    channel.disable();

    let mut uart_config = usart::Config::default();
    uart_config.baudrate = 115_200;
    let mut uart = Uart::new_blocking(p.USART3, p.PD9, p.PD8, uart_config).unwrap();

    // A marker for the latency measurement of SR-046: high from the end of a conversion until PWM
    // is set for that sample.
    let mut marker = Output::new(p.PG0, Level::Low, Speed::VeryHigh);
    let button = Input::new(p.PC13, Pull::Down);
    let mut adc = Adc::new(p.ADC1);
    let mut input = p.PA0.degrade_adc();

    banner(&mut uart);
    // The replay mode's monitor, from the last `C`. Each `S` steps it; any command can follow any other.
    let mut replaying: Option<monitor::State> = None;
    loop {
        let mut command = [0u8; 1];
        if uart.blocking_read(&mut command).is_err() {
            continue;
        }
        match command[0] {
            b'H' => banner(&mut uart),
            b'C' => {
                channel.disable();
                replaying = None;
                let mut bytes = [0u8; 8];
                if uart.blocking_read(&mut bytes).is_err() {
                    continue;
                }
                let offset = u16::from_le_bytes([bytes[0], bytes[1]]);
                let gain = u16::from_le_bytes([bytes[2], bytes[3]]);
                let i_max = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
                if offset > trip::ADC_MAX || gain == 0 || i_max > trip::I_MAX_LIMIT {
                    let _ = uart.blocking_write(b"e");
                    continue;
                }
                replaying = Some(monitor::State::new(trip::Config::new(offset, gain, i_max)));
                let _ = uart.blocking_write(b"c");
            }
            b'S' => {
                let mut bytes = [0u8; 3];
                if uart.blocking_read(&mut bytes).is_err() {
                    continue;
                }
                let Some(state) = replaying.as_mut() else {
                    let _ = uart.blocking_write(b"e");
                    continue;
                };
                let sample = trip::Sample {
                    counts: u16::from_le_bytes([bytes[0], bytes[1]]),
                    valid: bytes[2] & 1 != 0,
                    reset: bytes[2] & 2 != 0,
                };
                let actions = monitor::step(state, sample);
                if actions.pwm_enable {
                    channel.enable();
                } else {
                    channel.disable();
                }
                match actions.frame {
                    Some(frame) => {
                        let mut reply = [0u8; 9];
                        reply[0] = u8::from(actions.pwm_enable) | 2;
                        reply[1..].copy_from_slice(&frame);
                        let _ = uart.blocking_write(&reply);
                    }
                    None => {
                        let _ = uart.blocking_write(&[u8::from(actions.pwm_enable)]);
                    }
                }
            }
            b'P' => {
                let config = trip::Config::new(BOARD_OFFSET, BOARD_GAIN, BOARD_I_MAX);
                let mut state = monitor::State::new(config);
                let period = sys_hz / STEP_HZ;
                let mut next = DWT::cycle_count();
                loop {
                    let counts = adc.blocking_read(&mut input, SampleTime::CYCLES2_5);
                    marker.set_high();
                    let sample = trip::Sample { counts, valid: true, reset: button.is_high() };
                    let actions = monitor::step(&mut state, sample);
                    if actions.pwm_enable {
                        channel.enable();
                    } else {
                        channel.disable();
                    }
                    marker.set_low();
                    if let Some(frame) = actions.frame {
                        let _ = uart.blocking_write(&frame);
                    }
                    next = next.wrapping_add(period);
                    while (next.wrapping_sub(DWT::cycle_count()) as i32) > 0 {}
                }
            }
            _ => {}
        }
    }
}

/// What the run record needs of the board: the part, its silicon revision and its unique ID.
fn banner(uart: &mut Uart<'_, embassy_stm32::mode::Blocking>) {
    let idcode = pac::DBGMCU.idcode().read();
    // The unique ID, as three words: RM0481 7.3.4 makes a byte read of this area a bus error.
    let uid: [u32; 3] = core::array::from_fn(|i| unsafe { core::ptr::read_volatile((0x08FF_F800 as *const u32).add(i)) });
    let mut line = [0u8; 80];
    let mut n = 0;
    for &b in b"h5-monitor dev=" {
        line[n] = b;
        n += 1;
    }
    n += hex(&mut line[n..], idcode.dev_id() as u32, 3);
    for &b in b" rev=" {
        line[n] = b;
        n += 1;
    }
    n += hex(&mut line[n..], idcode.rev_id() as u32, 4);
    for &b in b" uid=" {
        line[n] = b;
        n += 1;
    }
    for word in uid {
        n += hex(&mut line[n..], word, 8);
    }
    line[n] = b'\r';
    line[n + 1] = b'\n';
    let _ = uart.blocking_write(&line[..n + 2]);
}

fn hex(out: &mut [u8], value: u32, digits: usize) -> usize {
    for i in 0..digits {
        let nibble = (value >> (4 * (digits - 1 - i))) & 0xf;
        out[i] = b"0123456789abcdef"[nibble as usize];
    }
    digits
}

/// The proof says that the monitor never panics, so only the shell, rustc or a gap in the stripper
/// can get here. Whatever the cause, PWM goes off and stays off.
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    cortex_m::interrupt::disable();
    pac::TIM1.bdtr().modify(|w| w.set_moe(false));
    pac::TIM1.ccer().modify(|w| w.set_cce(0, false));
    loop {
        cortex_m::asm::nop();
    }
}
