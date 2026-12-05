"""Enumerate all response tables on the minimal signed support in Raf1 Example 6."""
from itertools import combinations, product


levels = range(3)
cells = list(product(levels, repeat=2))  # (Rasgap, Kras); Rkip is absent
original = [((2, 1), 0), ((0, 2), 2), ((2, 0), 0), ((2, 1), 0)]


def fits(table, fifth):
    observations = original + [((2, 2), fifth)]
    return all(table[cells.index(cell)] == value for cell, value in observations)


def signed_and_minimal(table, fifth):
    rows = [table[3*i:3*i+3] for i in levels]
    if any(list(row) != sorted(row) for row in rows):
        return False
    if any(list(column) != sorted(column, reverse=True) for column in zip(*rows)):
        return False
    uses_rasgap = any(len(set(column)) > 1 for column in zip(*rows))
    uses_kras = any(len(set(row)) > 1 for row in rows)
    return (uses_rasgap, uses_kras) == [(True, False), (True, True), (False, True)][fifth]


def identify(tables, panel):
    return len({tuple(t[i] for i in panel) for t in tables}) == len(tables)


for fifth, expected, measurements in [(0, 3, 1), (1, 34, 5), (2, 1, 0)]:
    tables = [t for t in product(levels, repeat=9) if fits(t, fifth) and signed_and_minimal(t, fifth)]
    assert len(tables) == expected
    smallest = next(k for k in range(10) if any(identify(tables, p) for p in combinations(range(9), k)))
    assert smallest == measurements
    if fifth == 1:
        free = [0, 1, 3, 4, 5]
        assert identify(tables, free)
        center = (1, 1, 2, 0, 1, 1, 0, 0, 1)
        assert center in tables
        for i in free:
            assert any([j for j in range(9) if other[j] != center[j]] == [i] for other in tables)
    print(f"Raf1(202)={fifth}: {len(tables)} full tables on minimal signed support, "
          f"{smallest} further measurements sufficient and necessary in the worst case")
