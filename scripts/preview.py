"""Generate the README figure from the same exhaustive enumeration as the gallery."""
import json
from pathlib import Path

from figure_style import COLORS, CORAL, DARK, GOLD, LINE, MUTED, TEAL, TEXT, svg_start
from gallery import panels


OUT = Path(__file__).resolve().parents[1] / "images" / "rooms.svg"
EXAMPLE = 14  # One-based gallery index with monomers at opposite corners.
CELL = 32


def turn_marker(x, y):
    return (f'<circle cx="{x}" cy="{y}" r="6" fill="{DARK}" '
            f'stroke="{TEXT}" stroke-width="2"/>')


def room(n, singles, extras):
    w = n + 1
    board, marks = singles[EXAMPLE - 1]
    [(_, tx, ty)] = marks
    total = len(singles) + len(extras)
    yield f'<text y="40" font-size="26" font-weight="600">{n} × {w}</text>'
    yield f'<g transform="translate({-w * CELL // 2} {166 - n * CELL // 2})">'
    for index, tile in enumerate(board):
        if tile not in ">vo":
            continue  # The other cell of a domino.
        row, col = divmod(index, w)
        width, height = 1 + int(tile == ">"), 1 + int(tile == "v")
        # Board rows run upwards, while SVG coordinates run downwards.
        x, y = col * CELL, (n - row - height) * CELL
        yield (f'<rect x="{x + 1}" y="{y + 1}" width="{width * CELL - 2}" '
               f'height="{height * CELL - 2}" rx="2" fill="{COLORS[tile]}"/>')
    yield turn_marker(tx * CELL, (n - ty) * CELL)
    yield '</g>'
    yield f'<text y="321" font-size="24" font-weight="600">{total} tilings</text>'


def preview():
    rooms = json.loads(panels())
    yield from svg_start("Tatami tilings with two monomers",
                         "One example per size. The totals count all legal tilings, "
                         "including those with two turns.", 400, width=960)
    yield f'<path d="M320 24V326 M640 24V326 M32 346H928" stroke="{LINE}"/>'
    yield f'<g fill="{TEXT}" text-anchor="middle">'
    for i, (singles, extras) in enumerate(rooms):
        yield f'<g transform="translate({160 + 320 * i} 0)">'
        yield from room(i + 5, singles, extras)
        yield '</g>'
    yield '</g>'
    yield f'<g transform="translate(15 0)" fill="{MUTED}" font-size="18">'
    for x, w, h, color, text in ((78, 32, 15, TEAL, "Horizontal domino"),
                                 (333, 15, 30, GOLD, "Vertical domino"),
                                 (549, 19, 19, CORAL, "Monomer")):
        yield (f'<rect x="{x}" y="{373 - h / 2}" width="{w}" height="{h}" '
               f'rx="2" fill="{color}"/>')
        yield f'<text x="{x + w + 12}" y="379">{text}</text>'
    yield turn_marker(737, 373)
    yield '<text x="756" y="379">Turn center</text>'
    yield '</g>'
    yield '</svg>'


if __name__ == "__main__":
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text("\n".join(preview()) + "\n", encoding="utf-8", newline="\n")
