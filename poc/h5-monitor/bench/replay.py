#!/usr/bin/env python3
"""WS7 bench script (temporary, unpublished): the MCU leg of the differential.

    replay.py PORT CORPUS EXPECTED RECORD.json

Streams the corpus (poc/h5-monitor/vectors format) to the firmware's replay mode over the ST-LINK's
virtual COM port, writes the MCU's output in the same text format, compares it with EXPECTED (the
proved host binary's output, or rustc's while no compiler is at hand), and writes a run record.
Needs pyserial.
"""

import hashlib
import os
import json
import struct
import sys
import time

import serial


def read_exact(port, n):
    data = port.read(n)
    if len(data) != n:
        raise SystemExit(f"timeout: wanted {n} bytes, got {len(data)}")
    return data


# What a pass shows, by who built the image (the banner's build field; the rustc firmware has none).
CLAIMS = {
    "rustc": "The MCU binary is built by rustc from the stripped source and is tested against the reference here, not proved.",
    "rattle": "The MCU image is built by Rattle for the STM32H563 from the MIR that its verdict proved; this run tests it against the reference, and the image's own claim is the verdict's.",
}


def main():
    port_name, corpus_path, expected_path, record_path = sys.argv[1:5]
    port = serial.Serial(port_name, 115200, timeout=3)
    time.sleep(0.5)
    port.reset_input_buffer()
    port.write(b"H")
    deadline = time.time() + 5
    banner = ""
    while not banner.startswith("h5-monitor"):
        if time.time() > deadline:
            raise SystemExit("no h5-monitor banner")
        banner = port.readline().decode(errors="replace").strip()
    time.sleep(0.3)
    port.reset_input_buffer()
    print(banner)
    out = []
    started = time.time()
    with open(corpus_path) as corpus:
        for line in corpus:
            fields = line.split()
            if fields[0] == "config":
                offset, gain, i_max = map(int, fields[1:])
                port.write(b"C" + struct.pack("<HHI", offset, gain, i_max))
                ack = read_exact(port, 1)
                if ack != b"c":
                    raise SystemExit(f"config refused: {ack!r}")
                continue
            counts, valid, reset = map(int, fields)
            port.write(b"S" + struct.pack("<HB", counts, valid | (reset << 1)))
            head = read_exact(port, 1)[0]
            text = str(head & 1)
            if head & 2:
                text += " " + read_exact(port, 8).hex()
            out.append(text)
    port.write(b"H")
    elapsed = time.time() - started
    expected = open(expected_path).read().split("\n")
    mismatches = [i for i, (a, b) in enumerate(zip(out, expected)) if a != b]
    if len(out) != len([e for e in expected if e]):
        mismatches.append(-1)
    with open(record_path + ".mcu.txt", "w") as f:
        f.write("\n".join(out) + "\n")
    fields = dict(kv.split("=", 1) for kv in banner.split()[1:] if "=" in kv)
    built_by = fields.get("build", "rustc")
    image = os.environ.get("IMAGE", "h5-monitor-mcu-sram.elf")
    record = {
        "board": "NUCLEO-H563ZI",
        "part": "STM32H563ZI",
        "dev_id": fields.get("dev"),
        "rev_id": fields.get("rev"),
        "revision": {"1000": "A", "1001": "Z", "1007": "X", "100f": "W"}.get(fields.get("rev", ""), "unknown"),
        "uid": fields.get("uid"),
        "source": open("SOURCE").read().strip() if os.path.exists("SOURCE") else None,
        "image": image,
        "image_sha256": hashlib.sha256(open(image, "rb").read()).hexdigest(),
        "corpus_sha256": hashlib.sha256(open(corpus_path, "rb").read()).hexdigest(),
        "expected_from": expected_path,
        "steps": len(out),
        "mismatches": len(mismatches),
        "first_mismatches": mismatches[:10],
        "seconds": round(elapsed, 1),
        "result": "pass" if not mismatches else "fail",
        "built_by": built_by,
        "claim": CLAIMS[built_by],
    }
    with open(record_path, "w") as f:
        json.dump(record, f, indent=2)
    print(json.dumps(record, indent=2))
    return 0 if not mismatches else 1


if __name__ == "__main__":
    sys.exit(main())
