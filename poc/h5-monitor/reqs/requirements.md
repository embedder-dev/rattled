# Overcurrent safety monitor: software requirements

These are the seven software requirements (SRs) of the showcase monitor on the NUCLEO-H563ZI. [`h5-monitor.reqif`](h5-monitor.reqif) holds the same text as ReqIF 1.2, which codebeamer imports. Until the codebeamer project exists, this folder is the source, and the ReqIF file is written by hand. After that, the ReqIF file is codebeamer's export and this page follows it.

[`triage.md`](triage.md) sorts them into what is proved now, what needs the chip model, and what is verified another way.

## Terms

| Term | Meaning |
|---|---|
| Sample | One conversion of the phase-current ADC channel: a 12-bit count from 0 to 4095, a validity flag from the acquisition layer, and the state of the reset command |
| Control step | One call of the monitor for one sample. The monitor's outputs for a step are its PWM enable and, every 64th step, a status frame |
| Offset, gain | Calibration of the current sense path, fixed per board: `offset` in ADC counts (the count at 0 A), `gain` in mA per count as an unsigned Q8.8 number (`gain` / 256 mA per count) |
| Measured current | `I = (|counts − offset| × gain) >> 8` in mA, computed in integers |
| I_max | The trip threshold in mA, fixed at configuration time |
| Tripped | The state in which the monitor holds the PWM outputs disabled until a reset |

## Requirements

### SR-040 Safe state at start-up

From power-on reset until the monitor first accepts a reset command, the PWM outputs shall be inactive. The monitor shall accept a reset command only in a control step whose sample is valid and whose measured current does not exceed I_max.

### SR-041 No failure on any input

For every sequence of samples, including every count from 0 to 65535 and any validity flag, each control step shall return its outputs after a bounded number of operations, and the monitor shall never panic.

### SR-042 Overcurrent trip

If the measured current of a valid sample exceeds I_max, the monitor shall disable the PWM outputs in the outputs of the same control step, and shall enter the tripped state with the cause "overcurrent".

### SR-043 Trip latch

Once tripped, the monitor shall keep the PWM outputs disabled in every later control step until it accepts a reset command (SR-040 gives the condition for accepting one).

### SR-044 Invalid sample

A sample that the acquisition layer flags as invalid, or whose count is above 4095, shall be treated as a fault: the monitor shall disable the PWM outputs in the same control step and enter the tripped state with the cause "invalid sample".

### SR-045 Status frame

Every 64th control step, the monitor shall output an 8-byte status frame: `0xA5`, the format version `0x01`, the state (0 disarmed, 1 running, 2 tripped), the cause (0 none, 1 overcurrent, 2 invalid sample), the peak measured current over the valid samples of the last 64 steps in mA as a 16-bit little-endian number saturated at 65535, a frame counter that wraps at 256, and the XOR of the seven bytes before it. No other step shall output a frame.

### SR-046 Trip latency

The PWM outputs shall be inactive within 20 µs of the end of the ADC conversion of a sample that causes a trip.

## Readings of ambiguous text

Three points of the wording can be read more than one way. The specs read them like this.

1. **Is the threshold strict?** Yes. "Exceeds" means `I > I_max`, so a current equal to I_max does not trip.
2. **Which phase is measured?** One phase current, on one ADC channel, as a magnitude: a current in either direction counts. The demo board wires one AWG output to that channel.
3. **What happens on an invalid sample?** It trips and latches, like an overcurrent (SR-044). The monitor never holds or reuses an older sample.
