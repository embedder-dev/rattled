"""Run single Thumb instructions on QEMU's Cortex-M33 (MPS2 AN505) through its gdb stub.

    with QemuM33() as q:
        out = q.step(code, regs, xpsr, memory)

QEMU starts halted with a vector table whose reset handler spins. Each `step` writes the test
window at `DATA` (code at `CODE` included), the registers and xPSR, starts at `CODE`, single-steps,
and reads them back with CONTROL, the priority masks, the stack limits and PSP.
The core runs in Secure Thread mode, privileged, on the main stack; nothing here depends on the
Security Extension beyond that. Needs `qemu-system-arm` (8.2 or later).
"""

from __future__ import annotations

import os
import socket
import struct
import subprocess
import tempfile
import time

VTOR = 0x10000000  # SSRAM1, Secure alias: AN505 boots from here
DATA = 0x38000000  # SSRAM2, Secure alias: the test window, code included
CODE = DATA + 0x1000
STACK_TOP = 0x38010000
# Special registers that an instruction can change, all zero after reset. QEMU's gdb stub reads them
# but ignores writes to them and to IPSR, so a step that leaves one non-zero, or the core in an
# exception handler, restarts QEMU before the next step.
SPECIAL = ["control", "primask", "faultmask", "basepri", "msplim", "psplim", "psp"]


class QemuM33:
    def __init__(self, qemu: str = "qemu-system-arm"):
        self.qemu = qemu
        self.proc: subprocess.Popen | None = None
        self.sock: socket.socket | None = None
        self.regnums: dict[str, int] = {}

    # ------------------------------------------------------------ lifecycle

    def __enter__(self) -> "QemuM33":
        self.tmp = tempfile.TemporaryDirectory()
        self.restarts = 0
        self._start()
        return self

    def _start(self):
        image = os.path.join(self.tmp.name, "vectors.bin")
        with open(image, "wb") as f:
            # Initial SP, reset handler (Thumb), then `b .` at VTOR + 8.
            f.write(struct.pack("<II", STACK_TOP, VTOR + 8 + 1) + struct.pack("<H", 0xE7FE) + bytes(54))
        sock = socket.socket()
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
        sock.close()
        self.proc = subprocess.Popen(
            [self.qemu, "-M", "mps2-an505", "-cpu", "cortex-m33", "-nographic", "-monitor", "none",
             "-serial", "none", "-S", "-gdb", f"tcp:127.0.0.1:{port}",
             "-device", f"loader,file={image},addr={VTOR:#x}"],
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        for _ in range(100):
            try:
                self.sock = socket.create_connection(("127.0.0.1", port), timeout=10)
                self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                break
            except OSError:
                time.sleep(0.05)
        else:
            raise RuntimeError("QEMU's gdb stub did not start: " + (self.proc.stderr.read() or b"").decode())
        self.buf = b""
        self._read_regnums()
        self.shadow: bytearray | None = None  # what the test window holds now
        self.dirty = False  # the last step changed state that only a restart resets

    def _stop(self):
        if self.sock:
            try:
                self._send(b"k")
            except OSError:
                pass
            self.sock.close()
        if self.proc:
            self.proc.kill()
            self.proc.wait()

    def __exit__(self, *exc):
        self._stop()
        self.tmp.cleanup()

    # ------------------------------------------------------------ remote serial protocol

    def _send(self, payload: bytes):
        csum = sum(payload) & 0xFF
        self.sock.sendall(b"$" + payload + b"#%02x" % csum)

    def _recv(self) -> bytes:
        while True:
            start = self.buf.find(b"$")
            end = self.buf.find(b"#", start + 1) if start >= 0 else -1
            if start >= 0 and end >= 0 and len(self.buf) >= end + 3:
                payload = self.buf[start + 1:end]
                self.buf = self.buf[end + 3:]
                self.sock.sendall(b"+")
                return payload
            data = self.sock.recv(65536)
            if not data:
                raise RuntimeError("gdb stub closed the connection")
            self.buf += data

    def cmd(self, payload: str) -> str:
        self._send(payload.encode())
        return self._recv().decode()

    def _read_regnums(self):
        xml, offset = "", 0
        names = []
        # Collect every feature file the target description includes.
        files, seen = ["target.xml"], set()
        while files:
            name = files.pop(0)
            if name in seen:
                continue
            seen.add(name)
            text, offset = "", 0
            while True:
                part = self.cmd(f"qXfer:features:read:{name}:{offset:x},fff")
                text += part[1:]
                offset += len(part) - 1
                if part.startswith("l"):
                    break
            xml += text
            import re
            files += re.findall(r'<xi:include href="([^"]+)"', text)
        import re
        # Registers are numbered in order across files, unless regnum says otherwise.
        n = 0
        for m in re.finditer(r"<reg ([^>]*)>|<reg ([^>]*)/>", xml):
            attrs = dict(re.findall(r'(\w+)="([^"]*)"', m.group(0)))
            n = int(attrs.get("regnum", n))
            names.append(attrs["name"])
            self.regnums[attrs["name"]] = n
            n += 1

    def read_reg(self, name: str) -> int:
        r = self.cmd(f"p{self.regnums[name]:x}")
        return int.from_bytes(bytes.fromhex(r[:8]), "little")

    def write_reg(self, name: str, value: int):
        r = self.cmd(f"P{self.regnums[name]:x}={(value & 0xFFFFFFFF).to_bytes(4, 'little').hex()}")
        if r != "OK":
            raise RuntimeError(f"writing {name}: {r}")

    def write_mem(self, addr: int, data: bytes):
        for k in range(0, len(data), 0x400):
            chunk = data[k:k + 0x400]
            r = self.cmd(f"M{addr + k:x},{len(chunk):x}:{chunk.hex()}")
            if r != "OK":
                raise RuntimeError(f"writing memory at {addr + k:#x}: {r}")

    def read_mem(self, addr: int, size: int) -> bytes:
        out = b""
        for k in range(0, size, 0x400):
            n = min(0x400, size - k)
            out += bytes.fromhex(self.cmd(f"m{addr + k:x},{n:x}"))
        return out

    # ------------------------------------------------------------ one instruction

    def step(self, code: bytes | None, regs: list[int], xpsr: int, data: bytes, steps: int = 1) -> dict:
        """Run `steps` instructions from CODE. regs: r0-r14 (r13 is the main stack pointer). `code`,
        if given, goes at CODE over `data`."""
        want = bytearray(data)
        if code is not None:
            want[CODE - DATA:CODE - DATA + len(code)] = code
        if self.dirty:
            self._stop()
            self._start()
            self.restarts += 1
        self._sync(want)
        # 'G' takes r0-r15 then xPSR, as the 'g' answer lists them.
        values = regs[:15] + [CODE, xpsr | 1 << 24]
        r = self.cmd("G" + b"".join((v & 0xFFFFFFFF).to_bytes(4, "little") for v in values).hex())
        if r != "OK":
            raise RuntimeError(f"writing registers: {r}")
        for _ in range(steps):
            stop = self.cmd("s")
        g = bytes.fromhex(self.cmd("g"))
        vals = [int.from_bytes(g[4 * k:4 * k + 4], "little") for k in range(17)]
        out = {f"r{k}": vals[k] for k in range(13)}
        after = self.read_mem(DATA, len(want))
        self.shadow = bytearray(after)
        out.update(sp=vals[13], lr=vals[14], pc=vals[15], xpsr=vals[16], data=after, stop=stop)
        out["msp"] = self.read_reg("msp")
        for name in SPECIAL:
            out[name] = self.read_reg(name)
        self.dirty = any(out[name] for name in SPECIAL) or bool(out["xpsr"] & 0x1FF)
        return out

    def _sync(self, want: bytearray):
        """Write the window, or only the runs of bytes that differ from what it holds."""
        if self.shadow is None or len(self.shadow) != len(want):
            self.write_mem(DATA, bytes(want))
        else:
            k = 0
            while k < len(want):
                if want[k] == self.shadow[k]:
                    k += 1
                    continue
                j = k
                while j < len(want) and (want[j] != self.shadow[j] or j - k < 16 and j + 1 < len(want)):
                    j += 1
                self.write_mem(DATA + k, bytes(want[k:j]))
                k = j
        self.shadow = want
