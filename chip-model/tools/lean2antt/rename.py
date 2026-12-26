"""Gives the library that check.py lays out as ml a name of its own: rename.py SRC NAME."""

import re
import sys
from pathlib import Path

src, name = Path(sys.argv[1]), sys.argv[2]
mine = re.compile(r"(?<![\w.'-])ml\.")
for file in sorted(src.rglob("*.antt")):
    text = file.read_text("utf-8")
    renamed = mine.sub(name + ".", text)
    if renamed != text:
        file.write_text(renamed, "utf-8")
