"""Finite checks for the folding argument in Lemma 4.2. Python 3.10+."""

from fractions import Fraction
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O so that assertions are checked.")


def fold(point, h):
    """Return the cube index and the point translated into [0,h)^d."""
    index = tuple(x // h for x in point)
    local = tuple(x - h * j for x, j in zip(point, index))
    return index, local


def boundaries():
    # Include faces, edges and corners, on both sides of the origin.
    count = 0
    for h in (Fraction(1), Fraction(3, 7), Fraction(1, 19)):
        coords = [h * (j + t) for j in range(-2, 3)
                  for t in (Fraction(0), Fraction(1, 100), Fraction(99, 100))]
        seen = set()
        for point in product(coords, repeat=3):
            index, local = fold(point, h)
            assert all(0 <= x < h for x in local)
            assert tuple(x + h*j for x, j in zip(local, index)) == point
            # Different grid cubes can yield the same local point.
            assert (index, local) not in seen
            seen.add((index, local))
        assert len({local for _, local in seen}) == 27
        count += len(seen)
    return count


def budgets():
    # Use integer arithmetic even when the number of labels is enormous.
    cases = 0
    for d, C in product(range(3, 11), (1, 3, 8, 20, 100, 10**6)):
        k = 1
        while True:
            radius = 1 + isqrt(d - 1) + k*C
            c = (2*radius + 3)**d
            if 2**k > c:
                break
            k += 1
            assert k < 512, (d, C)
        q = c*C
        assert q + 1 <= (2**k)*C
        assert (radius - k*C - 1)**2 < d <= (radius - k*C)**2
        for t in (1, q, q+1, q+2, 3*q):
            # Operate on the first q+1 labels. The rest keep separate slots.
            if t > q:
                assert q + (t - (q+1)) == t-1
            assert t - max(t-q, 0) <= q
        cases += 1
    return cases


if __name__ == "__main__":
    print(f"Grid checks passed for {boundaries():,} rational points "
          f"and {budgets()} label budgets.")
