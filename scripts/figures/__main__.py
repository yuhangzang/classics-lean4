"""Export bilingual SVG figures for a classics-lean4 formalization suite."""

from __future__ import annotations

import argparse
import xml.etree.ElementTree as ET
from pathlib import Path

from . import SUITES


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate bilingual SVG figures.")
    parser.add_argument(
        "--suite",
        choices=sorted(SUITES),
        default="kempe",
        help="Figure suite to export (default: kempe).",
    )
    parser.add_argument("-o", "--out", type=Path, required=True, help="Output directory for SVGs.")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)

    for name, fn in SUITES[args.suite].items():
        for lang in ("zh", "en"):
            svg = fn(lang=lang)
            ET.fromstring(svg)  # strict XML check
            suffix = "" if lang == "zh" else "-en"
            dest = args.out / f"{name}{suffix}.svg"
            dest.write_text(svg, encoding="utf-8")
            print(f"wrote {dest}")


if __name__ == "__main__":
    main()
