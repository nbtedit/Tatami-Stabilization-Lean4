"""Exact SVG diagrams for steps 1 and 6. Run from the project root with Python 3."""

from xml.etree import ElementTree

from diagrams import OUT, SIGN, arrow, label, rect, stroke
from figure_style import (
    ACCENT, CELL_BG, CORAL, DARK, GOLD, LINE, MUTED, TEAL, TEXT, svg_start,
)
from enumerate_tatami import features, tiles
from verify import check


def circle(x, y, radius, fill, edge=CELL_BG, thickness=2):
    return (f'<circle cx="{x}" cy="{y}" r="{radius}" fill="{fill}" '
            f'stroke="{edge}" stroke-width="{thickness}"/>')


def local_rule():
    """The four possible edges in a square. Arrows point both ways along the chosen edge."""
    yield from svg_start("A and B on the same layer",
                     "A lies above and to the left of B. A rightward or downward arrow "
                     "at A, or a leftward or upward arrow at B, gives an internal pair.", 329)
    yield label(137, 46, "Layer p", 29, bold=True)
    for k, text in enumerate(("p − 1", "B", "A", "p + 1")):
        x, y = 93 + 88*(k % 2), 200 - 88*(k // 2)
        yield rect(x-43, y-43, 86, 86, (CELL_BG, GOLD, TEAL, CELL_BG)[k], LINE)
        yield label(x, y+10, text, 30 if k in (1, 2) else 24,
                    DARK if k in (1, 2) else TEXT, bold=k in (1, 2))
    yield (f'<path d="M116 135 L158 177" stroke="{DARK}" stroke-width="3" '
           'stroke-dasharray="5 4"/>')
    yield label(137, 290, "q(B) = q(A) + 2", 23, MUTED)
    yield stroke(274, 30, 274, 300)
    yield label(467, 46, "A = +", 31, bold=True)
    yield label(675, 46, "or", 26, MUTED, bold=True)
    yield label(883, 46, "B = −", 31, bold=True)

    # Board strings run left to right from the bottom row upwards.
    cases = (("oo><", 2, "Right"), ("vo^o", 2, "Down"),
             ("><oo", 1, "Left"), ("ovo^", 1, "Up"))
    assert set(tiles(2, 2, 2)) == {board for board, _, _ in cases}
    for mid, (board, source, heading) in zip((377, 557, 793, 973), cases):
        check(board, 2, 2, 2)
        assert SIGN[board[source]] == ("+" if source == 2 else "−")
        for i, token in enumerate(board):
            x, y = mid - 40 + 80*(i % 2), 196 - 80*(i // 2)
            color = CELL_BG if token == "o" else TEAL if source == 2 else GOLD
            yield rect(x-39, y-39, 78, 78, color, LINE)
            yield arrow(x, y, token, 20 if i == source else 14,
                        MUTED if token == "o" else DARK if i == source else "#364853")
        yield label(mid, 290, heading, 23, bold=True)
    yield "</svg>"


def layer(board, p):
    """Read a layer of a 7 by 8 board in order of increasing column."""
    return "".join(board[8*i+j] for j in range(8) for i in range(7) if i+j+1 == p)


def gap_data(board):
    data = []
    for p in range(15):
        row = layer(board, p)
        horiz, vert = row.count(">"), row.count("v")
        assert not horiz or not vert
        assert horiz + vert == sum(a in "<^" for a in layer(board, p+1))
        data.append((horiz+vert, "H" if horiz else "V" if vert else "–"))
    return data


def flow(x, y, end, color):
    """A horizontal arrow between two corner sketches."""
    dx = 10 if end > x else -10
    yield stroke(x, y, end, y, color, 3)
    for offset in (-8, 8):
        yield stroke(end-dx, y+offset, end, y, color, 3)


def normalize():
    """Two genuine tilings with the same normal form and different saved directions."""
    pair = [a for a in tiles(7, 8, 2) if features(a, 8) == (("V", 4, 2),) and a[6] == ">"]
    [a] = [z for z in pair if z[0] == "v"]
    [b] = [z for z in pair if z[0] == ">"]
    for board in (a, b):
        check(board, 7, 8, 2)
    assert [(k, a[k], b[k]) for k in range(56) if a[k] != b[k]] == [
        (0, "v", ">"), (1, "o", "<"), (8, "^", "o")]
    ga, gb = gap_data(a), gap_data(b)
    assert [c for c, _ in ga] == [c for c, _ in gb]
    assert [layer(a, i).count("o") for i in range(15)] == [
        layer(b, i).count("o") for i in range(15)]
    assert ga[:4] == [(0, "–"), (1, "V"), (0, "–"), (3, "V")]
    assert gb[1] == (1, "H")
    row = layer(a, 9)
    assert row == ">>>^^o" and ga[8][0] == 2 and ga[9][0] == 3

    yield from svg_start("Normalization at the lower-left corner",
                     "Layer 9 of tiling A has three outgoing cells, two incoming cells and "
                     "a single square. Tilings A and B share the same normal form. "
                     "The saved V or H recovers the original lower-left strip.", 802)
    yield label(274, 45, "A   ·   7 × 8", 29, bold=True)
    colors = {">": TEAL, "v": TEAL, "^": GOLD, "<": GOLD, "o": CORAL}
    for k, token in enumerate(a):
        i, j = divmod(k, 8)
        p = i+j+1
        x, y = 78 + 56*j, 432 - 56*i
        color = colors[token] if p == 9 else CELL_BG
        yield rect(x-27, y-27, 54, 54, color, LINE)
        yield arrow(x, y, token, 13, DARK if p == 9 else TEXT if p <= 2 else "#91a6b4")
    yield ('<path d="M48 462 V346 H108 V402 H164 V462 Z" fill="none" '
           f'stroke="{ACCENT}" stroke-width="3" stroke-linejoin="round"/>')
    yield stroke(530, 26, 530, 465)
    yield label(805, 45, "Layer 9", 29, bold=True)
    for i, token in enumerate(row):
        x = 625 + i*72
        yield rect(x-35, 68, 70, 70, colors[token], CELL_BG)
        yield arrow(x, 103, token, 17, DARK)
    for x, text in ((697, "3 out"), (863, "2 in"), (986, "1 monomer")):
        yield label(x, 166, text, 20, bold=True)
    yield stroke(570, 192, 1040, 192)
    yield label(805, 229, "Lower-left gaps", 28, bold=True)
    table = (("p", range(4)), ("Count", [v for v, _ in ga[:4]]),
             ("A", [s for _, s in ga[:4]]), ("B", [s for _, s in gb[:4]]),
             ("Normal", "HVHV"))
    for idx, (title, values) in enumerate(table):
        y = 273 + 43*idx
        if idx == 1:
            yield rect(565, y-29, 474, 39, TEAL, rounding=5, opacity=0.20)
        yield label(629, y, title, 22, bold=idx == 1)
        for p, value in enumerate(values):
            # Outlined letters mark conventions at gaps with no actual crossing.
            x = 743 + 86*p
            if idx == 4 and ga[p][0] == 0:
                yield rect(x-19, y-26, 38, 36, CELL_BG, MUTED, 7)
            yield label(x, y, value, 23, MUTED if idx == 0 else TEXT, bold=idx == 1)
    yield stroke(40, 494, 1040, 494)

    for mid, title, board in ((122, "A", a), (540, "Normal", a), (958, "B", b)):
        yield label(mid, 542, title, 28, bold=True)
        for k in (0, 1, 8):
            x, y = mid-45+90*(k % 8), 703-90*(k // 8)
            token = board[k]
            fill = CORAL if token == "o" else TEAL if board == b else GOLD
            yield rect(x-44, y-44, 88, 88, fill, CELL_BG)
            yield arrow(x, y, token, 19, DARK)
    for left, right, direction in ((246, 422, "V"), (834, 658, "H")):
        yield label((left+right)//2, 594, "Save "+direction, 24, ACCENT, bold=True)
        yield from flow(left, 617, right, ACCENT)
        yield from flow(right, 697, left, MUTED)
        yield label((left+right)//2, 740, "Restore "+direction, 23, MUTED)
    yield "</svg>"


def bisectors():
    """The sign of c is the sign of the linear form vanishing on its corner bisector."""
    n, w, px, py = 11, 12, 7, 3
    yield from svg_start("Four signed offsets for one centre P",
                     "P is (7,3) on an 11 by 12 board. The teal side has positive offset. "
                     "The short segment from P meets each bisector at a right angle. "
                     "The offsets from lower left, upper right, lower right and upper left "
                     "are 4, minus 3, 2 and minus 1.", 1000)
    yield label(540, 45, "11 × 12   ·   P = (7, 3)", 30, bold=True)
    yield stroke(540, 75, 540, 977)
    yield stroke(34, 527, 1046, 527)
    # c = dx (x − cx) + dy (y − cy). Each grid starts at corner (cx,cy).
    cases = (
        ((0, n),  (1, 1),   "d − b", "x + y = 11", -1),
        ((w, n),  (-1, 1),  "d − a", "x − y = 1", -3),
        ((0, 0),  (1, -1),  "a",     "x − y = 0",  4),
        ((w, 0),  (-1, -1), "b",     "x + y = 12", 2),
    )
    for i, ((cx, cy), (dx, dy), title, equation, value) in enumerate(cases):
        mid, top = 270 + 540*(i % 2), 119 + 466*(i // 2)

        def xy(x, y):
            return mid + 32*(x-w/2), top + 32*(n-y)

        def offset(x, y):
            return dx*(x-cx) + dy*(y-cy)

        c = offset(px, py)
        foot = (px-c*dx/2, py-c*dy/2)
        assert c == value and offset(*foot) == 0
        assert 0 <= foot[0] <= w and 0 <= foot[1] <= n
        assert 2*((px-foot[0])**2 + (py-foot[1])**2) == c*c
        color = ACCENT if c > 0 else CORAL
        yield label(mid, top-19, title+" = "+str(c).replace("-", "−"), 31, color, bold=True)
        yield rect(*xy(0, n), w*32, n*32, CELL_BG, rounding=0)
        x0, xn = cx + dy*cy/dx, cx - dy*(n-cy)/dx
        side = w if dx > 0 else 0
        polygon = ((x0, 0), (xn, n), (side, n), (side, 0))
        pts = " ".join(f"{x},{y}" for x, y in (xy(*q) for q in polygon))
        yield f'<polygon points="{pts}" fill="#20483f"/>'
        for x in range(1, w):
            yield stroke(*xy(x, 0), *xy(x, n), LINE)
        for y in range(1, n):
            yield stroke(*xy(0, y), *xy(w, y), LINE)
        yield rect(*xy(0, n), w*32, n*32, "none", TEXT, 0)
        yield stroke(*xy(x0, 0), *xy(xn, n), MUTED, 3)
        yield circle(*xy(cx, cy), 8, MUTED)
        for k in (-1, 1):
            x, y = w/2 + k*dx*4, n/2 + k*dy*3.5
            assert k*offset(x, y) > 0
            tx, ty = xy(x, y)
            yield circle(tx, ty, 19, ACCENT if k == 1 else CORAL)
            yield label(tx, ty+9, "+" if k == 1 else "−", 29, DARK, bold=True)
        fx, fy = xy(*foot)
        xp, yp = xy(px, py)
        yield stroke(xp, yp, fx, fy, color, 6)
        # A small square at the orthogonal projection. Both vectors are in SVG coordinates.
        ax, ay = (6 if xp > fx else -6), (6 if yp > fy else -6)
        yield (f'<path d="M{fx+ax} {fy+ay} l{-ay} {ax} l{-ax} {-ay}" '
               f'fill="none" stroke="{color}" stroke-width="2"/>')
        yield circle(xp, yp, 7, TEXT)
        yield label(xp, yp+35, "P", 26, bold=True)
        yield label(mid, top+388, equation, 25, MUTED)
    yield "</svg>"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all geometry and tiling checks are active.")
    OUT.mkdir(parents=True, exist_ok=True)
    for name, generate in (("local-rule", local_rule), ("normalize", normalize),
                           ("bisectors", bisectors)):
        svg = "\n".join(generate()) + "\n"
        ElementTree.fromstring(svg)
        (OUT/f"{name}.svg").write_text(svg, encoding="utf-8", newline="\n")
