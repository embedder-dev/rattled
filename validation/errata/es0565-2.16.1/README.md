# ES0565 2.16.1 reproducer: design

Status: run on the board in `mux` wiring, where the erratum reproduces ([results](#results-mux-wiring)). The `wired` run is still to come. Target: the NUCLEO-H563ZI, STM32H563ZI revision X (`DBGMCU_IDCODE` 0x10076484).

## The erratum

ES0565 (Rev 8, January 2026; Rev 9, November 2026), section 2.16.1, "Data corruption due to noisy receive line":

In our words: outside synchronous slave mode, a low glitch of less than half a bit in the second half of the stop bit can corrupt received data. The workarounds are to keep noise off the receive line or to filter the glitches out.

It affects revisions Z, X and W, not A. Our part is X, so the chip model's overlay expects *reproducible*. This is the showcase's bench demo: the erratum appears on demand and goes away with the workaround, on the same board and the same script.

## What we expect to see, and why

The receiver's rules (RM0481 Rev 5, §56.5.7, "USART receiver"):

- The line is sampled at 16 (OVER8 = 0) or 8 (OVER8 = 1) times the baud rate.
- **Start bit:** after three 1 samples and a falling edge, two groups of three samples are taken: samples 3, 5 and 7, and samples 8, 9 and 10. If every sample in both groups is 0, the start bit is confirmed. If at least two of three are 0 in each group, it is confirmed with NE set. Otherwise it is rejected, and the receiver returns to idle *with no flag* and waits for the next falling edge.
- **Data and stop bits:** with ONEBIT = 0, a majority vote of the three centre samples, with NE set if they differ; with ONEBIT = 1, one centre sample. A single stop bit is sampled on samples 8, 9 and 10, and FE is set if it isn't recognised. With NE or FE, the data still goes to RDR.
- The manual doesn't say when the search for the next start bit resumes after the stop bit.

A glitch in the *second* half of the stop bit is a falling edge after the stop bit has been sampled, so the receiver may take it for a start bit. A glitch shorter than half a bit leaves samples 8 to 10 high, so a correct receiver rejects that start bit silently and goes back to idle. The erratum says that on Z, X and W this goes wrong and data can be corrupted. The likeliest mechanism is that the receiver is still checking the false start when the next real start bit falls, so it locks onto the wrong edge and shifts the next frame. The reproducer must not assume this mechanism; it records enough to tell the cases apart (below).

A related erratum, ES0565 2.16.5 (all revisions, no workaround), says NE is still set by noise on the start bit with ONEBIT = 1. The classification below allows for it, so it isn't mistaken for 2.16.1.

So the experiment changes three things: where the glitch sits in the stop bit, how wide it is, and how soon the next frame starts. It predicts:

| Glitch | Next frame | Expected on rev X |
|---|---|---|
| none | back to back | no errors (control) |
| first half of the stop bit, before the sampling point | back to back | no errors (control) |
| over the sampling point (samples 8 to 10 of 16) | any | NE or FE as the RM specifies: correct behaviour, not the erratum |
| second half, shorter than half a bit | back to back | **corruption on some offsets and widths: the erratum** |
| second half | after an idle gap of 2 bits or more | probably no corruption; tells us whether the next frame is the victim |
| second half, through the filter (workaround) | back to back | no errors |

## Bench setup

Everything is on the one board; no second board or signal generator.

- **Receiver under test: USART2**, RX on PD6 (Zio CN9-4, D52). USART3 is the ST-LINK virtual COM port (PD8, PD9) and stays the console.
- **Line generator: one GPIO driven by GPDMA from a waveform table**, paced by a 32-bit timer's update request (TIM2 or TIM5; GPDMA request 76 `tim2_upd_dma` or 92 `tim5_upd_dma`, RM0481 Table 142). GPDMA reaches the GPIO ports on AHB2, so it can write `GPIOx_BSRR` (offset 0x18). A timer-paced write to BSRR isn't described in RM0481, so the first bench step checks it with the capture timer. The table holds one BSRR word per tick: the whole frame sequence including the glitch, so the frames and the glitch come from one driver and never fight over the line. At 115,200 baud and 32 ticks per bit the DMA runs at 3.7 MHz, so a glitch can be placed and sized in steps of 1/32 bit (271 ns). The pin is one of UM3115's free IOs on Zio, for example PG14 (CN10-12, D2), wired to PD6 through a 330 Ω series resistor.
- **Self-measurement:** the generator pin is also wired to a timer input-capture channel, for example TIM1_CH2 on PE11 (CN10-6, D5), capturing both edges at the timer's full clock. Each run records the glitch widths and positions it actually produced, so the record shows the stimulus, not just what we asked for. A logic analyser is an optional cross-check, not a dependency.
- **Workaround leg:** the same table passed through a glitch filter before it is played: any low pulse shorter than the filter's width is removed. That is the erratum's "add a filter" applied to the same noise, without rewiring. A physical RC filter on a jumper (for example 1 kΩ and 1 nF, about 1 µs) can be added later to show it in hardware.

Wiring (three jumper wires, series resistor on the RX link) will be confirmed against UM3115 Rev 3 and the board's solder bridges before anything is connected. The bench driver keeps its own copy of these notes; this file is the reference the record points to.

## Firmware and run

A small reproducer firmware, separate from the instruction stub, runs from SRAM and reads a sweep table that the driver loads over SWD:

1. Configure the clocks (recorded: SYSCLK, and the USART2 kernel clock and its source, `RCC_CCIPR1.USART2SEL`, which resets to PCLK1), USART2 (baud, OVER8, ONEBIT, 8N1, FIFO off), the generator timer and DMA, and the capture timer.
2. For each cell of the sweep, play N frame pairs: frame A with the glitch in its stop bit, then frame B after the gap. Data patterns vary per pair (0x55, 0xAA, 0x00, 0xFF, 0x80, 0x01, and seeded random bytes).
3. For each pair, record what USART2 received: the bytes, and ISR's FE, NE, ORE and PE flags per byte, and the captured edges.
4. At the end, write a result block to SRAM and halt on `bkpt`. The driver reads it over SWD, as with the stub.

The sweep (first pass, about 4 minutes at 115,200 baud):

| Axis | Values |
|---|---|
| Glitch start | 0 to 31/32 of the stop bit, in steps of 1/32 |
| Glitch width | 1/32 to 15/32 of a bit (always shorter than half a bit) |
| Gap before frame B | 0, 1/2 and 2 bits |
| Oversampling | OVER8 = 0 and 1 |
| ONEBIT | 0 and 1 |
| Filter | off and on |
| Pairs per cell | 10,000, the settling rule for anything racy |

Then repeat the cells that showed corruption at 9,600 baud, to check that the effect scales with the bit time.

## Classifying each pair

| Class | Meaning |
|---|---|
| `clean` | A and B received exactly, no flags |
| `flagged` | received with NE, FE or ORE set, and the flag is explained by where the glitch sat (it covered a sampling point) |
| `silent` | wrong data in A or B with no flag set |
| `lost` or `extra` | a byte missing, or one more byte than sent |
| `unexplained` | a flag where the glitch should not have caused one, other than NE from ES0565 2.16.5 with ONEBIT = 1 |

The erratum's signature is `silent`, `lost`, `extra` or `unexplained` in the second-half cells, with none in the control cells or with the filter on.

## Outcome and record

- **Reproduced:** at least one second-half cell has a non-zero corruption count with the filter off; every control cell and every filter-on cell is clean over 10,000 pairs.
- **Not reproduced:** every cell is clean or correctly flagged over 10,000 pairs. With one part, this is "not reproduced on this part", not "absent from revision X".
- **Harness error:** any corruption in a control cell, or a captured glitch that differs from the table by more than one tick. The run is void and is not recorded as evidence.

The run writes a v0 run record (`format/record.schema.json`) with the board's UID and revision read at the start, the firmware hash, the sweep file and its hash, the measured clocks, and per-cell counts by class. The chip model gets the status for the 2.16.1 overlay and the corrupting cells (offset, width, gap) as the shape of the "may also corrupt" behaviour; the showcase gets the record and one cell that reproduces reliably for the demo. The record lands in `validation/records/` after a person has read it, since that folder is trusted.

## Results (mux wiring)

Two runs on the NUCLEO-H563ZI at revision X, both with the same firmware binary (sha256 `ff95daec…`), from SRAM, filter off unless stated, OVER8 and ONEBIT off unless stated. Offsets and widths are in ticks of 1/32 bit from the start of frame A's stop bit; the gap is in ticks from the end of that stop bit to frame B's start bit.

**First pass**, run `9ae6fc9c` (`records/h563-revX/2026-12-20-9ae6fc9c`): 675 cells of 1,000 pairs over offsets 0 to 31, widths 2 to 14 and gaps 0, 16 and 64 ticks. It counted 293,505 clean pairs, 251,084 flagged, 129,784 silent, 565 lost, 62 extra and 0 unexplained. Controls were clean. Glitches over offsets 14 to 19 got NE or FE, the documented behaviour at the stop bit's sampling point, so `sweep.py`'s sampling window is now ticks 14 to 19 (it was 14 to 21 when this run was classified; no cell at offsets 20 or 21 was flagged, so the counts don't change). Lost and extra pairs (565 and 62) came only from three cells: 14-tick glitches with no gap, at offsets 13 to 15. Those glitches cover the sampling point, and that run didn't save raw bytes, so why bytes go missing there isn't known yet; a rerun of the three cells with `rx.jsonl.gz` would tell. (The classifier's `unexplained` count is only for unexpected flags.)

**Confirm pass**, run `127c4f5d` (`records/h563-revX/2026-12-20-127c4f5d`): 25 cells of 10,000 pairs, 7 min 21 s. 120,411 clean, 10,000 flagged, 119,589 silent, 0 lost, 0 extra, 0 unexplained, and no overflow or DMA error.

| Cells (offset, width, gap) | Silent pairs of 10,000 |
|---|---|
| Controls, no glitch, gaps 0, 16, 64 | 0 |
| (24, 4, 64), (20, 2, 16), (22, 8, 16), (28, 2, 64), (26, 6, 64) | 9,964 each |
| The same five with the filter | 0 |
| (24, 4, 64) with OVER8, ONEBIT, or both | 9,964 each |
| (22, 8, 64), (22, 9, 64), (22, 10, 64) | 9,964, 5,001, 0 |
| (24, 4) at gaps 10, 11, 12, 13 | 0, 4,984, 9,964, 9,964 |
| (24, 4, 0), back to back | 0 |
| (16, 2, 64), over the sampling point | 0 (10,000 flagged, NE or FE on A) |

The 36 clean pairs in each 9,964 cell are the pairs where A is 0xFF, for which the corruption gives the same byte.

**What the corruption is.** In all 119,589 silent pairs, frame A, the frame whose stop bit holds the glitch, is received as `(A >> 1) | 0x80` with no flag, and frame B is correct. B was wrong in none of the 250,000 pairs. The received byte is what the receiver would hold after shifting in one more 1 before moving the byte to RDR. It happens when all of these hold:

- the glitch starts at tick 20 or later of the stop bit, after the sampling point;
- it ends before the stop bit does (width 9 at offset 22 corrupts half the pairs, width 10 none);
- the line then stays idle long enough: frame B's start bit must begin about 20 ticks or more after the glitch starts (at offset 24, gap 11 corrupts every other pair and gap 12 every pair). Back-to-back frames are clean.

The glitch also delays A's RXNE: corrupted bytes arrive 21 to 29 ticks later than in the controls (the times include the firmware's polling delay). That delay alone is not corruption: at gap 10, A is just as late and correct.

This is not the mechanism the prediction table above expected. The current frame is the victim, not the next one, and an idle gap after the glitch is what lets the corruption happen. OVER8 and ONEBIT don't change it.

**Status: reproduced in `mux` mode** by the bar in "Outcome and record": second-half cells corrupt with the filter off, and every control and filter-on cell is clean over 10,000 pairs. Two limits remain. In `mux` mode the glitch never crosses the pin and nothing measures the stimulus, so a `wired` run must confirm it. And the filter cells drop the glitch from the waveform table, which models an ideal external filter; they show the classification and controls are sound, not that a physical filter works.

## Wiring modes

The firmware runs from SRAM: the driver loads it and the cell table over SWD (OpenOCD, CPU access port AP1), so nothing is written to flash.

- **`mux` (no wires):** PD6 is held high (pull-up and ODR high), and the DMA writes GPIOD_MODER instead of a BSRR, switching PD6 between AF7 and output mode. In AF7, USART2 hears the high pin; in output mode, USART2's RX input reads 0. So USART2 sees the waveform while the pin itself stays high. Nothing is captured, so `stimulus_ok` is null, and the glitch never crosses the physical pin, so a `wired` run must confirm any result. The control cells show whether the mode works (they must come back clean).

  An earlier `self` mode drove PD6 as an output with AF7 still selected. It doesn't work on this part: run `2026-12-20-ac34ed01` lost every pair, because in output mode USART2's RX input reads a constant 0 whatever the pin does. That was measured by hand too: with the pin held high in output mode, USART2 saw a break. RM0481's GPIO chapter doesn't describe this. A manual test of the `mux` idea from the debugger, at 122 baud, received 0xF0, 0x0F, 0x55 and 0xA3 with no FE or NE.
- **`wired`:** PG14 drives PD6 through the resistor, and PE11 captures PG14's edges. This is the configuration above, and it confirms a `mux` result with a measured stimulus on the real pin.

Check the pins and solder bridges on the physical board before wiring it.

## Files

| File | Does |
|---|---|
| `firmware/` | The reproducer: builds each block of frame pairs as a BSRR waveform, plays it with GPDMA1 channel 0 paced by TIM2, polls USART2, and captures edges with TIM1 CH2 and GPDMA1 channel 1. `layout.h` is the table and result layout |
| `sweep.py` | The sweep plans (`smoke`, `first`, `confirm`), the cell table, the result decoder, and the per-pair classification |

The bench driver (`errata_2_16_1.py`, not part of this repository) runs a plan in chunks that fit the result area and writes `cells.jsonl`, `results.jsonl` (one classified row per cell), `rx.jsonl.gz` (every received word) and a v0 `record.json`.

The first pass trades pairs for coverage: 1,000 pairs per cell over 675 cells. Cells that show corruption are then rerun at 10,000 pairs, with the filter on, and with OVER8 and ONEBIT varied.

## Open points

- A `wired` run, to confirm the `mux` result with the glitch on the pin and a measured stimulus.
- GPDMA to GPIO timing: the BSRR write lands a fixed number of AHB cycles after the timer request. The fixed delay doesn't matter, but jitter would; the capture timer measures it.
- Whether 2.16.1 also shows with the USART FIFO on. First pass is FIFO off; a second pass can add it.
