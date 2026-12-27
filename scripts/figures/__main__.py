"""Export all bilingual Kempe (1877) SVG figures to a target directory."""

from __future__ import annotations

import argparse
import xml.etree.ElementTree as ET
from pathlib import Path

from . import FIGURES


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate Kempe (1877) bilingual SVG figures.")
    parser.add_argument("-o", "--out", type=Path, required=True, help="Output directory for SVGs.")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)

    for name, fn in FIGURES.items():
        for lang in ("zh", "en"):
            svg = fn(lang=lang)
            ET.fromstring(svg)  # strict XML check
            suffix = "" if lang == "zh" else "-en"
            dest = args.out / f"{name}{suffix}.svg"
            dest.write_text(svg, encoding="utf-8")
            print(f"wrote {dest}")


if __name__ == "__main__":
    main()
