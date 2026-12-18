"""The Taminator wordmark in the terminal, in a 6-pixel font drawn with two pixels per
character cell (`▀`/`▄`: upper pixel in the foreground colour, lower one in the background
colour; empty pixels keep the terminal's background). Shown only on a colour terminal;
`TAMINATOR_NO_LOGO=1` or `NO_COLOR` turns it off."""
from __future__ import annotations

import os
import sys

PALETTE = {"T": (235, 235, 235), "G": (139, 212, 42)}       # "Tam", "inator"

GLYPHS = {
    "T": ["#####", "..#..", "..#..", "..#..", "..#..", "..#.."],
    "m": [".....", "####.", "#.#.#", "#.#.#", "#.#.#", "#.#.#"],
    "o": ["....", ".##.", "#..#", "#..#", "#..#", ".##."],
    "t": [".#..", ".#..", "###.", ".#..", ".#..", "..##"],
    "a": [".....", ".###.", "....#", ".####", "#...#", ".####"],
    "r": ["....", "#.##", "##..", "#...", "#...", "#..."],
    "i": ["#", ".", "#", "#", "#", "#"],
    "n": ["....", "###.", "#..#", "#..#", "#..#", "#..#"],
}


def banner() -> list[str]:
    """The wordmark as rows of palette letters ('.' empty)."""
    rows = [""] * 6
    for i, ch in enumerate("Taminator"):
        for r in range(6):
            rows[r] += GLYPHS[ch][r].replace("#", "T" if i < 3 else "G") + "."
    return rows


def _color(rgb, bg: bool, truecolor: bool) -> str:
    r, g, b = rgb
    if truecolor:
        return f"\x1b[{48 if bg else 38};2;{r};{g};{b}m"
    q = lambda v: 0 if v < 48 else 1 if v < 115 else (v - 35) // 40
    if abs(r - g) < 10 and abs(g - b) < 10:            # grey ramp
        idx = 16 if r < 8 else 231 if r > 238 else 232 + (r - 8) // 10
    else:
        idx = 16 + 36 * q(r) + 6 * q(g) + q(b)
    return f"\x1b[{48 if bg else 38};5;{idx}m"


def render(rows: list[str], truecolor: bool = True, indent: int = 1) -> list[str]:
    if len(rows) % 2:
        rows = rows + ["." * len(rows[0])]
    out = []
    for top, bot in zip(rows[::2], rows[1::2]):
        line, last = [" " * indent], None
        for a, b in zip(top, bot):
            ta, tb = PALETTE.get(a), PALETTE.get(b)
            if ta is None and tb is None:
                code, ch = "\x1b[0m", " "
            elif tb is None:
                code, ch = "\x1b[0m" + _color(ta, False, truecolor), "▀"
            elif ta is None:
                code, ch = "\x1b[0m" + _color(tb, False, truecolor), "▄"
            else:
                code, ch = _color(ta, False, truecolor) + _color(tb, True, truecolor), "▀"
            line.append(("" if code == last else code) + ch)
            last = code
        out.append("".join(line).rstrip() + "\x1b[0m")
    return out


def show(out=None, tagline: str = "") -> None:
    out = out or sys.stdout
    if (os.environ.get("TAMINATOR_NO_LOGO") or os.environ.get("NO_COLOR") or not out.isatty()
            or os.environ.get("TERM") in (None, "dumb")):
        return
    try:
        import shutil
        rows = banner()
        if shutil.get_terminal_size((80, 24)).columns < len(rows[0]) + 2:
            return
        lines = render(rows, os.environ.get("COLORTERM") in ("truecolor", "24bit"))
        if tagline:
            lines.append(" " + tagline)
        out.write("\n".join(lines) + "\n\n")
        out.flush()
    except Exception:
        pass
