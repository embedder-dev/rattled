//! Runs the proved monitor over a vector file on standard input (poc/h5-monitor/vectors/README.md).
//! This file is in the Rust dialect, and it is the same as rust/runner's main.rs, so that the two
//! builds differ only in the monitor that they call.

use std::io::{self, BufRead, BufWriter, Write};
use std::process::ExitCode;

fn main() -> ExitCode {
    let stdin = io::stdin();
    let mut out = BufWriter::new(io::stdout().lock());
    let mut state = None;
    for (number, line) in stdin.lock().lines().enumerate() {
        let line = line.expect("standard input is text");
        let fields: Vec<u32> = match line.split_whitespace().skip(usize::from(line.starts_with("config"))).map(str::parse).collect() {
            Ok(fields) => fields,
            Err(_) => return fail(number, "not a number"),
        };
        if line.starts_with("config") {
            let [offset, gain, i_max] = fields[..] else { return fail(number, "config takes 3 numbers") };
            if offset > 4095 || gain == 0 || gain > 65535 || i_max > trip::I_MAX_LIMIT {
                return fail(number, "config out of range");
            }
            state = Some(monitor::State::new(trip::Config::new(offset as u16, gain as u16, i_max)));
            continue;
        }
        let Some(state) = state.as_mut() else { return fail(number, "no config yet") };
        let [counts, valid, reset] = fields[..] else { return fail(number, "a step takes 3 numbers") };
        if counts > 65535 || valid > 1 || reset > 1 {
            return fail(number, "step out of range");
        }
        let sample = trip::Sample { counts: counts as u16, valid: valid == 1, reset: reset == 1 };
        let actions = monitor::step(state, sample);
        let _ = write!(out, "{}", u8::from(actions.pwm_enable));
        if let Some(frame) = actions.frame {
            let _ = write!(out, " ");
            for byte in frame {
                let _ = write!(out, "{byte:02x}");
            }
        }
        let _ = writeln!(out);
    }
    ExitCode::SUCCESS
}

fn fail(number: usize, why: &str) -> ExitCode {
    eprintln!("line {}: {why}", number + 1);
    ExitCode::FAILURE
}
