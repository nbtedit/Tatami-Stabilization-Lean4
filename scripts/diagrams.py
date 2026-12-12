"""Build the explanatory SVGs from exact cell data using only the standard library."""
from pathlib import Path

from enumerate_tatami import tiles, features
from figure_style import (
    CANVAS, CELL_BG, COLORS, CORAL, DARK, GOLD, LINE, MUTED, TEAL, TEXT, svg_start,
)
from verify import check


N, W, M = 4, 5, 2
OUT = Path(__file__).resolve().parents[1] / "images"
# The enumerator stores rows from bottom to top. SVG y increases downwards.
DELTA = {">": (1, 0), "<": (-1, 0), "v": (0, -1), "^": (0, 1)}
SIGN = {">": "+", "^": "+", "<": "−", "v": "−", "o": "0"}


def example():
    # The vertical pair of dominoes is centred at (2,2). Both monomers
    # occupy right-hand corners. These conditions pick out a unique board.
    [board] = [a for a in tiles(N, W, M)
               if a[W-1] == a[-1] == "o" and features(a, W) == (("V", 2, 2),)]
    check(board, N, W, M)
    return board


def rect(x, y, w, h, fill, edge="none", rounding=4, opacity=1):
    return (f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rounding}" '
            f'fill="{fill}" fill-opacity="{opacity}" stroke="{edge}"/>')


def label(x, y, value, size=20, color=TEXT, bold=False):
    return (f'<text x="{x}" y="{y}" text-anchor="middle" font-size="{size}" '
            f'fill="{color}" font-weight="{700 if bold else 400}">{value}</text>')


def stroke(x, y, a, b, color=LINE, thickness=1):
    return (f'<line x1="{x}" y1="{y}" x2="{a}" y2="{b}" '
            f'stroke="{color}" stroke-width="{thickness}" stroke-linecap="round"/>')


def arrow(x, y, c, length=12, ink=TEXT):
    if c == "o":
        return f'<circle cx="{x}" cy="{y}" r="{length//2}" fill="{ink}"/>'
    dx, dy = DELTA[c]
    tip_x, tip_y = x + length*dx, y + length*dy
    head = (length+1)//2
    result = [stroke(x-length*dx, y-length*dy, tip_x, tip_y, ink, 3)]
    for k in (-1, 1):
        result.append(stroke(tip_x, tip_y, tip_x-head*(dx+k*dy),
                             tip_y-head*(dy-k*dx), ink, 3))
    return "".join(result)


def positions(board, left, top, size):
    """Return each cell's centre in the drawing and its original index."""
    for k, c in enumerate(board):
        i, j = divmod(k, W)
        yield k, c, left + size*j + size//2, top + size*(N-1-i) + size//2


def names(board):
    result = {}
    pairs, singles = iter("ABCDEFGHI"), iter("ST")
    for k, c in enumerate(board):
        if c in ">v":
            result[k] = result[k + (1 if c == ">" else W)] = next(pairs)
        elif c == "o":
            result[k] = next(singles)
    return result


def matching(board):
    yield from svg_start("One tiling, three representations",
                     "Each repeated letter names one pair. S and T are fixed points. "
                     "Arrows point to partners and dots mark monomers.", 390)
    ids = names(board)
    for j in (360, 720):
        yield stroke(j, 24, j, 365)
    for panel, title in enumerate(("Tiling", "Pairing", "Arrows")):
        centre = 180 + 360*panel
        left, top, size = centre - 140, 82, 56
        yield label(centre, 44, title, 30, bold=True)
        if panel:
            for i in range(N):
                yield label(left-15, top+size*(N-1-i)+34, i+panel-1, 17, MUTED)
            for j in range(W):
                yield label(left+size*j+28, top+size*N+21, j+panel-1, 17, MUTED)
        for k, c, x, y in positions(board, left, top, size):
            if not panel:
                if c in ">vo":
                    w, h = size*(1+(c == ">")), size*(1+(c == "v"))
                    yield rect(x-27, y+29-h, w-2, h-2, COLORS[c], DARK)
                continue
            yield rect(x-27, y-27, 54, 54, COLORS[c], CANVAS, opacity=0.9)
            if panel == 1:
                if c == "o":
                    yield f'<circle cx="{x}" cy="{y}" r="19" fill="{TEXT}"/>'
                yield label(x, y+8, ids[k], 24, DARK, bold=True)
            else:
                yield arrow(x, y, c, ink=DARK)
        caption = ("9 dominoes + 2 monomers", "Row, column   ·   from 0",
                   "Column, row   ·   from 1")[panel]
        yield label(centre, 364, caption, 19, MUTED)
    yield "</svg>"


def diagonals(board):
    yield from svg_start("Read each diagonal from upper left to lower right",
                     "Layer 4 reads down, down, up, up. Gaps 3 and 4 are both vertical. "
                     "Gap 7 is empty and layer 8 is the last layer.", 492)
    yield stroke(493, 23, 493, 469)
    yield label(247, 48, "Layer 4", 30, bold=True)
    left, top, size = 48, 91, 80
    for k, c, x, y in positions(board, left, top, size):
        i, j = divmod(k, W)
        focus = i+j+1 == 4
        bg = TEAL if focus else CORAL if c == "o" else CELL_BG
        yield rect(x-39, y-39, 78, 78, bg, LINE)
        yield arrow(x, y, c, 14, DARK if focus or c == "o" else MUTED)
        if focus:
            yield label(x+24, y-13, SIGN[c], 24, DARK, bold=True)
    # Show the direction of reading, clear of the four cell arrows.
    yield stroke(50, 93, 68, 111, DARK, 3)
    yield stroke(68, 111, 68, 101, DARK, 3)
    yield stroke(68, 111, 58, 111, DARK, 3)
    for i in range(3):
        x, y = left+(i+1)*size, top+(i+1)*size
        yield stroke(x-13, y-13, x+13, y+13, DARK, 3)
    yield stroke(348, 391, 370, 413, DARK, 3)
    yield stroke(370, 413, 360, 413, DARK, 3)
    yield stroke(370, 413, 370, 403, DARK, 3)
    yield f'<circle cx="208" cy="251" r="8" fill="{DARK}" stroke="{TEXT}" stroke-width="2"/>'
    yield label(247, 459, "One turn at (2, 2)", 22, MUTED)

    for x, title in ((546,"Layer"), (675,"Arrows"), (844,"Signs"), (992,"Next gap")):
        yield label(x, 47, title, 21, bold=True)
    yield stroke(516, 65, 1056, 65)
    for p in range(1, N+W):
        row = [board[i*W+j] for j in range(W) for i in range(N) if i+j+1 == p]
        y = 89 + (p-1)*46
        dirs = set(row).intersection(">v")
        assert len(dirs) <= 1
        gap = ("H" if ">" in dirs else "V" if "v" in dirs else
               "empty" if p < N+W-1 else "—")
        if p == 4:
            yield rect(513, y-20, 542, 40, TEAL, opacity=0.20)
        if p in (3, 4):
            yield rect(963, y-17, 58, 34, GOLD, rounding=4)
        yield label(546, y+7, p, 21, bold=p == 4)
        for j, c in enumerate(row):
            offset = 18*(2*j+1-len(row))
            yield arrow(675+offset, y, c, 10)
            yield label(844+offset, y+8, SIGN[c], 24, bold=True)
        yield label(992, y+7, gap, 21, DARK if p in (3, 4) else TEXT, bold=p in (3, 4))
    yield stroke(516, 437, 1056, 437)
    yield label(784, 470, "Gaps 3 and 4 both carry vertical dominoes.", 20, MUTED)
    yield "</svg>"


def tile_shapes(board, n, w, left, top, size, highlight=None):
    """Tile outlines keep the shared edge of a domino invisible."""
    for k, c in enumerate(board):
        if c not in ">vo":
            continue
        row, col = divmod(k, w)
        width, height = 1+(c == ">"), 1+(c == "v")
        x, y = left + col*size, top + (n-row-height)*size
        active = highlight is None or k in highlight
        yield rect(x+1, y+1, width*size-2, height*size-2,
                   COLORS[c] if active else "#536977", DARK, 2)


def junctions():
    yield from svg_start("The test at a single vertex",
                     "Four squares meet in the first board. One or two dominoes "
                     "inside the block prevent this in the next two boards.", 256)
    for panel, board in enumerate(("oooo", "><oo", "vv^^")):
        assert (board in set(tiles(2, 2, board.count("o")))) == (panel > 0)
        x = 180 + panel*360
        yield from tile_shapes(board, 2, 2, x-74, 23, 74)
        yield (f'<circle cx="{x}" cy="97" r="9" fill="none" '
               f'stroke="{DARK}" stroke-width="3"/>')
        yield label(x, 205, ("0 pairs", "1 pair", "2 pairs")[panel], 23, bold=True)
        yield label(x, 233, "Allowed" if panel else "Forbidden", 20,
                    MUTED if panel else CORAL)
    yield "</svg>"


def choices():
    yield from svg_start("Two independent choices give four tilings",
                     "All four boards have a vertical turn at (4,2). "
                     "Only the three cells at each bottom corner vary.", 330)
    group = [a for a in tiles(7, 8, 2) if features(a, 8) == (("V", 4, 2),)]
    by_choice = {}
    variable = {0, 1, 8, 6, 7, 15}
    for a in group:
        check(a, 7, 8, 2)
        assert all(c == group[0][i] for i, c in enumerate(a) if i not in variable)
        left = "V" if a[0] == "v" else "H"
        right = "H" if a[6] == ">" else "V"
        by_choice[left, right] = a
    assert len(group) == len(by_choice) == 4
    for i, (left, right) in enumerate((("V","H"), ("H","H"), ("V","V"), ("H","V"))):
        x = 135 + 270*i
        board = by_choice[left, right]
        yield label(x, 34, "ABCD"[i], 23, bold=True)
        yield from tile_shapes(board, 7, 8, x-112, 50, 28, variable)
        yield (f'<circle cx="{x}" cy="190" r="5" fill="{DARK}" '
               f'stroke="{TEXT}" stroke-width="1.5"/>')
        yield label(x, 279, f"Left strip   {left}", 19, bold=True)
        yield label(x, 305, f"Track 6   {right}", 19, MUTED)
    yield "</svg>"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all tiling checks are active.")
    data = example()
    OUT.mkdir(parents=True, exist_ok=True)
    for name, parts in (("matching", matching(data)), ("diagonals", diagonals(data)),
                        ("junctions", junctions()), ("choices", choices())):
        (OUT/f"{name}.svg").write_text("\n".join(parts)+"\n",
                                        encoding="utf-8", newline="\n")

