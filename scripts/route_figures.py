"""Draw tracks, turn edges and the overlap test from enumerated tatami boards.

Run from the project root with python scripts/route_figures.py.
Coordinates (X,Y) start at (1,1) in the lower left. The integer layer is
p = X + Y - 1, and q = X - Y. Only screen coordinates count downwards.
"""
from itertools import pairwise
from xml.etree import ElementTree as ET

from diagrams import OUT, arrow, label, rect, stroke
from figure_style import (
    ACCENT, CANVAS, CELL_BG, CORAL, DARK, GOLD, LINE, MUTED, TEAL, TEXT, svg_start,
)
from enumerate_tatami import features, tiles
from verify import check, path_range

QUIET = "#8299a9"
TURN_LAYER = "#354e5c"


def signed(k):
    return str(k).replace("-", "−")


def circle(x, y, radius, fill, edge="none", thickness=1):
    return (f'<circle cx="{x}" cy="{y}" r="{radius}" fill="{fill}" '
            f'stroke="{edge}" stroke-width="{thickness}"/>')


def dash(x, y, a, b, color, thickness=2):
    # Explicit segments survive SVG renderers that ignore stroke-dasharray.
    pieces = []
    for k in range(5):
        t, u = (k + .25) / 5, (k + .75) / 5
        pieces.append(f"M{x+t*(a-x):.1f} {y+t*(b-y):.1f} "
                      f"L{x+u*(a-x):.1f} {y+u*(b-y):.1f}")
    return f'<path d="{" ".join(pieces)}" stroke="{color}" stroke-width="{thickness}"/>'


def sample(x, y, color, text):
    yield stroke(x-18, y, x+18, y, color, 14)
    yield label(x+62, y+7, text, 20, bold=True)


def cells(board, w):
    return {(i % w + 1, i // w + 1): c for i, c in enumerate(board)}


def layer(xy):
    x, y = xy
    return x + y - 1


def track(xy, parity):
    x, y = xy
    q = x - y
    return q if q % 2 == parity else q - 1


def gaps(board):
    result = {}
    for xy, c in board.items():
        if c in ">v":
            direction = "H" if c == ">" else "V"
            assert result.setdefault(layer(xy), direction) == direction
    return result


def examples():
    # Select A and B by their turns and the positions of their monomers.
    a_boards = list(tiles(7, 8, 2))
    b_boards = list(tiles(6, 7, 2))
    assert len(a_boards) == 50 and len(b_boards) == 58
    [a] = [z for z in a_boards if features(z, 8) == (("V", 4, 2),)
           and z[1] == z[15] == "o"]
    [b] = [z for z in b_boards if set(features(z, 7)) == {("V", 1, 4), ("V", 6, 2)}
           and z[1] == z[34] == "o"]
    # Same P as A but another orientation requires a different monomer count.
    [h] = [z for z in tiles(7, 8, 4) if features(z, 8) == (("H", 4, 2),)]
    check(a, 7, 8, 2)
    check(b, 6, 7, 2)
    check(h, 7, 8, 4)
    return cells(a, 8), cells(b, 7), cells(h, 8)


def partitions(a):
    """Show all 21 cells before and including the turn, in both partitions."""
    region = {xy for xy in a if layer(xy) <= 6}
    pairs, outward, singles = [], [], []
    for x, y in sorted(region):
        c = a[x, y]
        if c == "o":
            singles.append((x, y))
        elif c in ">v":
            target = (x + (c == ">"), y + (c == "v"))
            if target in region:
                pairs.append(((x, y), target))
            else:
                assert layer(target) == 7 and c == "v"
                outward.append((x, y))
    assert singles == [(2, 1)] and outward == [(5, 2), (6, 1)]
    assert len(pairs) == 9 and len(region) == 21
    assert {xy for pair in pairs for xy in pair} | set(outward + singles) == region

    yield from svg_start("Two partitions of the same 21 cells of tiling A",
                     "Coloured bands are tracks. The nine dark segments connect "
                     "partners inside the triangle. Every segment crosses tracks "
                     "on the left and stays on one track on the right. Two cells "
                     "point into layer 7 and the open ring marks one monomer.", 598)
    yield stroke(540, 24, 540, 513)

    def match(x, y, a, b):
        # A pale outline keeps links visible between two different bands.
        for color, width in ((TEXT, 8), (DARK, 5)):
            yield stroke(x, y, a, b, color, width)
            for i, j in ((x, y), (a, b)):
                yield circle(i, j, 4.5 + width / 2, color)

    def outside(x, y):
        for color, width in ((TEXT, 8), (DARK, 5)):
            yield circle(x, y, 4.5 + width / 2, color)
            yield stroke(x, y, x, y-49, color, width)
            for k in (-1, 1):
                yield stroke(x, y-49, x+9*k, y-39, color, width)

    for parity in (0, 1):
        left, bottom, step = 54+540*parity, 473, 60

        def point(x, y):
            return left + step*x-30, bottom-step*y+30

        cx = left+216
        yield label(cx, 42, ("Even tracks", "Odd tracks")[parity]+"   ·   p ≤ 6", 30, bold=True)
        yield label(cx, 76, ("All 9 pairs cross between tracks",
                             "All 9 pairs stay within tracks")[parity], 21, MUTED)
        for i in range(1, 7):
            yield label(point(i, 1)[0], bottom+24, i, 18, MUTED)
            yield label(left-17, point(1, i)[1]+6, i, 18, MUTED)
        for xy in sorted(region):
            x, y = point(*xy)
            edge = TEXT if layer(xy) == 6 else LINE
            yield rect(x-29, y-29, 58, 58, CELL_BG, edge, 3)

        bands = {}
        for xy in sorted(region, key=layer):
            bands.setdefault(track(xy, parity), []).append(xy)
        assert sorted(bands) == list(range(parity-6, 6, 2))
        assert sorted(map(len, bands.values())) == list(range(1, 7))
        palette = ["#94c4e4", GOLD, CORAL, TEAL, "#c3afe4", "#d6d875"]
        if parity:
            palette[2], palette[3] = TEAL, CORAL
        for t, color in zip(sorted(bands), palette):
            path = bands[t]
            assert layer(path[-1]) == 6
            for xy, next_xy in pairwise(path):
                assert layer(next_xy) == layer(xy)+1
                assert xy[0] == next_xy[0] or xy[1] == next_xy[1]
                yield stroke(*point(*xy), *point(*next_xy), color, 40)
            x, y = point(*path[-1])
            if len(path) == 1:
                yield circle(x, y, 20, color)
            yield stroke(x+16, y-16, x+36, y-36, MUTED, 1.5)
            yield stroke(x+36, y-36, x+49, y-36, MUTED, 1.5)
            yield rect(x+49, y-51, 74, 30, color, rounding=7)
            yield label(x+86, y-29, f"t = {signed(t)}", 19, DARK, bold=True)

        for src, dst in pairs:
            assert (track(src, parity) == track(dst, parity)) == bool(parity)
            yield from match(*point(*src), *point(*dst))
        for xy in singles:
            yield circle(*point(*xy), 10, TEXT, DARK, 4)
        for xy in outward:
            yield from outside(*point(*xy))

    yield stroke(24, 524, 1056, 524)
    yield rect(53, 547, 28, 28, CELL_BG, TEXT, 3)
    yield label(149, 568, "Layer 6", 20)
    yield from match(272, 561, 332, 561)
    yield label(431, 568, "Internal pair", 20)
    yield circle(585, 561, 12, TEXT)
    yield circle(585, 561, 9, TEXT, DARK, 3)
    yield label(664, 568, "Monomer", 20)
    yield '<g transform="translate(783 561) rotate(90)">'
    yield from outside(0, 0)
    yield "</g>"
    yield label(945, 568, "Partner in layer 7", 20)
    yield "</svg>"


def routes(a):
    """Compare the same arrows on the portion p <= 6 of two partitions."""
    def segment(t):
        return sorted((xy for xy in a if layer(xy) <= 6 and track(xy, t % 2) == t),
                      key=layer)

    wrong = segment(-2)
    assert wrong == [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]
    assert "".join(a[xy] for xy in wrong) == "^v^v^"
    assert [track(xy, 1) for xy in wrong] == [-1, -3, -1, -3, -1]
    selected = set(segment(-3) + segment(-1))
    for x, y in wrong:
        partner = x, y + (1 if a[x, y] == "v" else -1)
        assert partner not in wrong and partner in selected
        assert track((x, y), 1) == track(partner, 1)
    assert [gaps(a).get(p) for p in range(1, 7)] == ["V", None, "V", "H", "V", "V"]

    yield from svg_start("Before the turn in tiling A",
                     "The five arrows on the even track from the left wall to layer 6 "
                     "all lead off that segment. On odd tracks −1 and −3, they pair "
                     "within the highlighted paths.", 568)
    yield stroke(540, 24, 540, 524)
    for panel, paths in enumerate(({-2: CORAL}, {-3: GOLD, -1: TEAL})):
        cx = 270 + panel * 540
        step, left, bottom = 54, cx-216, 482

        def point(x, y):
            return left + step*x - 27, bottom - step*y + 27

        yield label(cx, 42, ("Unselected track", "Selected tracks")[panel], 30, bold=True)
        for i, (t, color) in enumerate(paths.items()):
            yield from sample(cx-32 + (2*i-panel)*84, 77, color, f"t = {signed(t)}")
        for x in range(1, 9):
            yield label(point(x, 1)[0], bottom + 24, x, 17, MUTED)
        for y in range(1, 8):
            yield label(left-18, point(1, y)[1]+6, y, 17, MUTED)
        for xy in a:
            x, y = point(*xy)
            p = layer(xy)
            fill = TURN_LAYER if p == 6 else CELL_BG if p < 6 else "#16222d"
            yield rect(x-26, y-26, 52, 52, fill, LINE, 3)

        # A broad coloured path is geometric. Thin arrows still give the actual mate.
        highlighted = {xy for t in paths for xy in segment(t)}
        for t, color in paths.items():
            for i, j in pairwise(segment(t)):
                yield stroke(*point(*i), *point(*j), color, 36)
        for xy, c in a.items():
            if xy in highlighted:
                ink = DARK
            elif xy in selected:
                ink = TEXT
            else:
                ink = MUTED if layer(xy) <= 6 else QUIET
            yield arrow(*point(*xy), c, 12, ink)
        for j in range(1, 6):
            x, y = left+step*j, bottom-step*(6-j)
            yield stroke(x-10, y-10, x+10, y+10, MUTED, 2)
        yield circle(left+4*step, bottom-2*step, 8, DARK, TEXT, 2)
    yield rect(272, 531, 25, 22, TURN_LAYER, LINE, 3)
    yield label(366, 549, "Layer 6", 20)
    yield circle(554, 542, 8, DARK, TEXT, 2)
    yield label(681, 549, "Turn at P = (4, 2)", 20)
    yield "</svg>"


def join(a, h):
    """Draw the same three layers in (q,p) coordinates for each orientation."""
    yield from svg_start("Joining two regions along layer 6",
                     "The numbers are q. The highlighted diamond is the central "
                     "two-by-two block. Solid edges carry dominoes. Dashed edges "
                     "are available but unused. The two boards have different "
                     "numbers of monomers.", 578)
    yield label(540, 42, "P = (4, 2)      ·      u = 6      ·      v = 2", 28, bold=True)
    yield stroke(24, 65, 1056, 65)
    yield stroke(24, 280, 1056, 280)
    yield stroke(24, 496, 1056, 496)
    for board, y0, orient in ((a, 172, "V"), (h, 388, "H")):
        data = {(layer(xy), xy[0]-xy[1]): c for xy, c in board.items()}
        assert gaps(board)[5] == gaps(board)[6] == orient
        m = list(board.values()).count("o")
        yield label(60, y0-2, orient*2, 29, bold=True)
        yield label(60, y0+27, f"m = {m}", 19, MUTED)
        for p in (5, 6, 7):
            yield label(147, y0+(6-p)*64+7, f"p = {p}", 19, TEXT if p == 6 else MUTED, p == 6)

        def point(p, q):
            return 606+64*q, y0+64*(6-p)

        # The four neighbours of the grid vertex (4,2) form a diamond in (q,p).
        x0, _ = point(6, 2)
        yield (f'<polygon points="{x0-64},{y0} {x0},{y0-64} {x0+64},{y0} '
               f'{x0},{y0+64}" fill="#57472d"/>')
        dq = 1 if orient == "H" else -1
        occupied = set()
        for p, color in ((5, ACCENT), (6, GOLD)):
            for q in range(-6, 7):
                src, dst = (p, q), (p+1, q+dq)
                if src not in data or dst not in data:
                    continue
                paired = data[src] == (">" if orient == "H" else "v")
                t = min(q, q+dq)
                beta = paired if orient == "H" else not paired
                assert beta == (t >= 2 if p == 5 else t < 2)
                if paired:
                    assert occupied.isdisjoint({src, dst})
                    occupied.update((src, dst))
                    yield stroke(*point(*src), *point(*dst), color, 8)
                else:
                    yield dash(*point(*src), *point(*dst), color, 3)
        for p, q in sorted(data):
            if 5 <= p <= 7:
                x, y = point(p, q)
                if p == 6:
                    assert (p, q) in occupied
                yield circle(x, y, 21 if p == 6 else 18,
                             DARK if p == 6 else MUTED, TEXT if p == 6 else MUTED, 1.5)
                yield label(x, y+7, signed(q), 20, TEXT if p == 6 else DARK, p == 6)
        yield circle(x0, y0, 7, DARK, TEXT, 2)
        yield label(x0, y0-14, "P", 20, bold=True)
    yield stroke(54, 535, 104, 535, ACCENT, 7)
    yield label(182, 542, "In · gap 5")
    yield stroke(312, 535, 362, 535, GOLD, 7)
    yield label(444, 542, "Out · gap 6")
    yield dash(564, 535, 614, 535, MUTED, 3)
    yield label(708, 542, "Unused edge")
    yield circle(864, 535, 18, MUTED)
    yield label(864, 541, "q", 22, DARK, True)
    yield label(968, 542, "Cell label")
    yield "</svg>"


def overlap(b):
    """Draw example B as given, without normalizing either corner."""
    n, w, u1, u2, v1, v2 = 6, 7, 5, 8, -3, 4
    assert [gaps(b).get(p) for p in range(1, 12)] == [
        "V", None, "H", "V", "V", "H", "V", "V", "H", None, "H"]
    i = set(range(-u1, u1))
    j = set(range(u2-2*n, 2*w-u2))
    through = {t for t in range(-n, w)
               if path_range(n, w, t)[0] <= u1 and path_range(n, w, t)[1] >= u2}
    assert i & j == through
    chosen = {t for t in through if t % 2}
    assert sorted(chosen) == [-3, -1, 1, 3]
    assert {t for t in through if (t < v1) != (t >= v2)} == {-4, 4}

    yield from svg_start("Two vertical turns in tiling B",
                     "The two centres are five units apart horizontally. Nine "
                     "geometric tracks span layers 5 to 8. Four odd indices are "
                     "selected. The red rings at −4 and 4 mark conflicts avoided "
                     "by the parity condition.", 494)
    yield stroke(457, 22, 457, 471)
    yield label(229, 41, "Two turns in a 6 × 7 room", 28, bold=True)
    yield label(229, 77, "Gaps 5, 6, 7    ·    V   H   V", 20, MUTED)
    left, bottom, step = 40, 420, 54
    for xy, c in b.items():
        x, y = left+step*xy[0]-27, bottom-step*xy[1]+27
        p = layer(xy)
        fill = TEAL if p == u1 else GOLD if p == u2 else CELL_BG
        yield rect(x-26, y-26, 52, 52, fill, LINE, 3)
        yield arrow(x, y, c, 12, DARK if p in (u1, u2) else TEXT if u1 < p < u2 else MUTED)
    for k, (u, v) in enumerate(((u1, v1), (u2, v2)), 1):
        x, y = left+step*(u+v)//2, bottom-step*(u-v)//2
        yield circle(x, y, 14, DARK, TEXT, 2)
        yield label(x, y+6, k, 17, TEXT, True)
        yield stroke(x, bottom+4, x, 463, MUTED, 2)
    x1, x2 = left+step, left+step*6
    yield stroke(x1, 454, x2, 454, MUTED, 2)
    yield rect(139, 439, 180, 30, CANVAS)
    yield label(229, 461, "x₂ − x₁ = 5", 22, bold=True)

    yield label(768, 41, "Tracks spanning both layers", 28, bold=True)
    yield label(653, 77, "I = [−5, 4]", 21, ACCENT, True)
    yield label(884, 77, "J = [−4, 5]", 21, GOLD, True)

    def column(t):
        return 804 + 46*t

    for t in range(-5, 6):
        yield stroke(column(t), 137, column(t), 374, LINE)
        yield label(column(t), 123, signed(t), 19, TEXT, True)
    yield label(512, 123, "t", 23, bold=True)
    for y, name, band, color in ((164, "I", i, ACCENT), (228, "J", j, GOLD),
                                  (292, "I ∩ J", through, MUTED), (356, "Odd", chosen, TEXT)):
        yield label(512, y+7, name, 19, color, True)
        if band != chosen:
            yield stroke(column(min(band)), y, column(max(band)), y, color, 3)
        for t in range(-5, 6):
            x = column(t)
            if t in band:
                yield circle(x, y, 11 if band == chosen else 8, color)
                if band == through and t in (-4, 4):
                    yield circle(x, y, 15, "none", CORAL, 3)
            else:
                yield circle(x, y, 3.5, QUIET)
    yield stroke(484, 395, 1052, 395)
    yield circle(517, 421, 8, "none", CORAL, 3)
    yield label(791, 428, "Both conflicting indices, −4 and 4, are even.", 19, CORAL)
    yield label(768, 466, "Selected tracks    −3,  −1,  1,  3", 21, bold=True)
    yield "</svg>"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the tilings and coordinates.")
    a, b, h = examples()
    OUT.mkdir(parents=True, exist_ok=True)
    for name, figure in (("partitions", partitions(a)), ("routes", routes(a)),
                         ("join", join(a, h)), ("overlap", overlap(b))):
        svg = "\n".join(figure) + "\n"
        ET.fromstring(svg)
        (OUT / f"{name}.svg").write_text(svg, encoding="utf-8", newline="\n")
