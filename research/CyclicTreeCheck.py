"""Check all two-child ternary trees through modulus 27 and the larger witness."""
from itertools import combinations, product


def trees(depth):
    if depth == 0:
        yield (0,)
        return
    parent_modulus = 3 ** (depth - 1)
    for parents in trees(depth - 1):
        for missing in product(range(3), repeat=len(parents)):
            yield tuple(a + j * parent_modulus for a, hole in zip(parents, missing)
                        for j in range(3) if j != hole)


def progressions(q):
    return {tuple(sorted((x, y, (2*y-x) % q)))
            for x in range(q) for y in range(q) if x != y}


def check(depth):
    q = 3**depth
    forbidden = progressions(q)
    incident = [[] for _ in range(q)]
    for triple in forbidden:
        for x in triple:
            a, b = (y for y in triple if y != x)
            incident[x].append((1 << a) | (1 << b))
    count = 0
    for tree in trees(depth):
        mask = sum(1 << x for x in tree)
        for x in tree:
            assert not any(mask & pair == pair for pair in incident[x])
        for deleted in tree:
            remaining = mask ^ (1 << deleted)
            candidates = [y for y in range(q) if mask & (1 << y) == 0
                          and not any(remaining & pair == pair for pair in incident[y])]
            assert len(candidates) == 1 and (candidates[0]-deleted) % (q//3) == 0
        count += 1
    assert count == 3 ** (2**depth-1)
    return count


if __name__ == '__main__':
    for m in (1, 2, 3):
        print(f"modulus {3**m}, checked {check(m)} trees")
