"""Exact arithmetic for arXiv:2208.02726, Example 6 and the example after Corollary 9."""
from collections import Counter
from itertools import combinations, permutations, product


def supports(points, p):
    """Enumerate minimum-by-inclusion supports directly from the output table."""
    n = len(points[0])
    masks = [set(s) for k in range(n + 1) for s in combinations(range(n), k)]
    collisions = [[(a, b) for a, b in combinations(range(len(points)), 2)
                   if all(points[a][i] == points[b][i] for i in mask)] for mask in masks]
    for labels in product(range(p), repeat=len(points)):
        minimal = []
        for mask, pairs in zip(masks, collisions):
            if not any(s <= mask for s in minimal) and all(labels[a] == labels[b] for a, b in pairs):
                minimal.append(mask)
        yield labels, minimal


def shift(points, i):
    fibers = Counter(x[:i] + x[i+1:] for x in points)
    return frozenset(a[:i] + (v,) + a[i:] for a, count in fibers.items() for v in range(count))


def stair(points, order):
    for i in order:
        points = shift(points, i)
    return points


def standard_by_evaluation(points, p, order):
    """Lex standard monomials via independent columns of the evaluation matrix."""
    monomials = sorted(product(range(p), repeat=len(order)), key=lambda a: tuple(a[i] for i in order))
    basis = {}
    standard = set()
    for a in monomials:
        column = []
        for point in points:
            value = 1
            for u, e in zip(point, a):
                value = value * pow(u, e, p) % p
            column.append(value)
        for k in sorted(basis):
            coefficient = column[k]
            column = [(x - coefficient*y) % p for x, y in zip(column, basis[k])]
        pivot = next((i for i, x in enumerate(column) if x), None)
        if pivot is not None:
            basis[pivot] = [x*pow(column[pivot], -1, p) % p for x in column]
            standard.add(a)
    assert len(standard) == len(points)
    return frozenset(standard)


def staircases(points, p):
    orders = list(permutations(range(len(points[0]))))
    result = {}
    for order in orders:
        result[order] = stair(points, order)
        assert result[order] == standard_by_evaluation(points, p, order)
    return set(result.values())


def main():
    p = 3
    u = [(2,1,1), (0,0,2), (2,0,0), (2,0,1)]
    v = [(0,1,0), (1,1,0), (2,1,0), (2,1,2)]
    assert len(staircases(v, p)) == 1 and len(staircases(u, p)) > 1
    add_minset, add_basis = [], []
    for x in sorted(set(product(range(3), repeat=3)) - set(u)):
        design = u + [x]
        records = list(supports(design, p))
        if all(len(options) == 1 for _, options in records):
            add_minset.append(x)
        if len(staircases(design, p)) == 1:
            add_basis.append(x)
        if x == (2,0,2):
            assert next(iter(staircases(design, p))) == {(0,0,0),(1,0,0),(0,1,0),(0,0,1),(0,0,2)}
            for labels, options in records:
                a, b, c, d, e = labels
                expected = ({0} if b != e else set()) | ({1} if a != d else set())
                if c != d or d != e:
                    expected.add(2)
                assert options == [expected]
            predictions = [s for t,s in records if t[:4] == (0,2,0,0)]
            assert predictions == [[{0}], [{0,2}], [{2}]]
    assert add_minset == [(0,0,0), (0,0,1), (2,0,2)] and add_basis == [(2,0,2)]
    print("23 additions x 243 output tables. Unique minset for every output:", add_minset)
    print("Unique marked reduced basis:", add_basis, "; Raf1=0,1,2 gives {x},{x,z},{z}.")
    four = [(0,0,0),(1,0,0),(0,1,1),(1,1,1)]
    assert all(any(sum(q != r for q, r in zip(x, y)) == 1 for y in four) for x in four)
    assert next(s for t,s in supports(four,2) if t == (0,0,1,1)) == [{1},{2}]
    seven = [a for a in product(range(3), repeat=2) if a not in {(1,2),(2,1)}]
    assert all(len(s) == 1 for _, s in supports(seven,3))
    steps = staircases(seven, 3)
    box = set(product(range(3), repeat=2))
    assert steps == {frozenset(box-{(2,1),(2,2)}), frozenset(box-{(1,2),(2,2)})}
    assert all((x*x*y-x*y*y) % 3 == 0 for x, y in seven)
    print("Four-point and seven-point counterexamples reproduced; 2187 labelings on seven points.")


if __name__ == "__main__":
    main()
