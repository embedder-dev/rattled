# Vectors

`gen.py SEED STEPS` writes the fixed corpus of the differential. The same arguments always give the same file. The demo's corpus is `gen.py 42 100000`.

## Text format

The host harness (`host/`, proved Rattle) and the rustc runner (`rust/runner`) read the same input and must print the same output.

Input, one line each:

- `config OFFSET GAIN I_MAX`: a new monitor, in decimal. `OFFSET` ≤ 4095, 0 < `GAIN` ≤ 65535, `I_MAX` ≤ 8388607 mA.
- `COUNTS VALID RESET`: one step. `COUNTS` is 0 to 65535, and the flags are 0 or 1.

Output, one line per step: `1` or `0` for the PWM enable, and on a step with a status frame, a space and the frame's eight bytes in hex.

## Serial format of the MCU's replay mode

115200 baud, 8N1, on the ST-LINK's virtual COM port (USART3).

| Host sends | MCU replies |
|---|---|
| `H` | A banner line: `h5-monitor dev=DEV rev=REV build=rattle` from Rattle's image (`chip/`), `h5-monitor dev=DEV rev=REV uid=UID` from rustc's (`mcu/`) |
| `C`, offset (u16), gain (u16), I_max (u32), little-endian | `c`, or `e` for a configuration out of range |
| `S`, counts (u16, little-endian), flags (bit 0 valid, bit 1 reset), after a `C` | One byte: bit 0 PWM enable, bit 1 a frame follows; then the frame's 8 bytes if there is one |
| `P` | Starts the physical mode, which only a reset of the board ends: it samples the ADC pin (PA5 in `chip/`, PA0 in `mcu/`) at 10 kHz and sends status frames |

The firmware starts with the banner, so a run record can name the part and its silicon revision.
