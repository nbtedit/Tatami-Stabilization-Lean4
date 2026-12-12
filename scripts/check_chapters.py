"""Check the worked examples against enumeration from the local tile rule.

The partition key is read directly from a board. In particular the central
monomer of a vortex does not by itself specify whether its turn is HH or VV.
"""
from collections import Counter, defaultdict
from enumerate_tatami import tiles
from route_figures import cells, examples, gaps, layer
from stable import models
from verify import check, one


def read_key(board, w):
    """Find the unique turn from occupied gaps and recover (a,b,h)."""
    grid = cells(board, w)
    directions = gaps(grid)
    [u] = [p for p, d in directions.items() if directions.get(p-1) == d]
    row = sorted((x-y, c) for (x, y), c in grid.items() if x+y-1 == u)
    last_plus = max(q for q, c in row if c in ">^")
    first_minus = min(q for q, c in row if c in "<v")
    v = (last_plus + first_minus)//2
    assert all((q < v) == (c in ">^") and (q > v) == (c in "<v")
               for q, c in row)
    return v, w-u, int(directions[u] == "H")


def group_boards(n, m):
    w = n+1
    result = defaultdict(set)
    for board in tiles(n, w, m):
        check(board, n, w, m)
        result[read_key(board, w)].add(board)
    return result


def main():
    # The two illustrated rooms and the HH comparison in the joining diagram.
    a, b, hh = examples()
    assert sum(layer(xy) <= 6 for xy in a) == 21
    assert [gaps(a).get(p) for p in range(1, 7)] == ["V", None, "V", "H", "V", "V"]
    assert [gaps(hh)[p] for p in (5, 6)] == ["H", "H"]
    assert [gaps(b).get(p) for p in range(1, 12)] == [
        "V", None, "H", "V", "V", "H", "V", "V", "H", None, "H"]
    print("A and B: 50 and 58 tilings, original gaps checked")

    # Compare every actual group against the proposed tiling reconstruction.
    counts = {}
    for n in (7, 8):
        w = n+1
        groups = group_boards(n, 2)
        counts[n] = {k: len(v) for k, v in groups.items()}
        seen = set()
        for model in models(2, 1, n):
            x, y, kind, _, exponent = model
            key = (x-y)//2, w-(x+y)//2, int(kind == "H")
            assert key not in seen and key in groups
            seen.add(key)
            rebuilt = list(one(n, w, model))
            assert len(rebuilt) == len(groups[key]) == 2**exponent
            assert set(rebuilt) == groups[key]
        assert seen == set(groups)
        sizes = Counter(counts[n].values())
        assert sizes == {1: 10, 2: 8, 4: 6}
        print(f"{n}x{w}: {len(groups)} groups, 10 x 1 + 8 x 2 + 6 x 4 = 50")
    assert counts[8] == {(1-a, b, h): k for (a, b, h), k in counts[7].items()}
    assert counts[7][2, 2, 0] == counts[8][-1, 2, 0] == 4
    print("All 24 terms agree under a -> 1-a")

    # P=(7,3) in the same rectangle, with different numbers of monomers.
    for kind, m, exponent in (("V", 4, 4), ("H", 6, 2)):
        groups = group_boards(11, m)
        h = int(kind == "H")
        assert (4, 2, 1-h) not in groups
        actual = groups[4, 2, h]
        assert len(actual) == 2**exponent
        assert actual == set(one(11, 12, (14, 6, kind, 0, exponent)))
        print(f"11x12 at (7,3): {kind*2}, m={m}, {len(actual)} tilings")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are active.")
    main()
