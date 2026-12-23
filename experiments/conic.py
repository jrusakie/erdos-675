"""Independently check the table and the dilation in the Pell conic note."""

from fractions import Fraction
from math import isqrt


def core(n):
    for k in range(isqrt(n), 0, -1):
        if n % (k*k) == 0:
            return n // (k*k)
    raise ValueError(n)


def represented_as_integer(n):
    return any(isqrt(n-x*x)**2 == n-x*x for x in range(isqrt(n)+1))


def pattern(xs, j):
    a, b, c, d = xs
    assert b > a and c == a + j*(b-a) and d == c + b-a


def check():
    rows = [
        ({1}, (8, 10, 20, 40), 3, (41, 45, 61, 65), 5),
        ({5}, (36, 40, 72, 90), 5, (97, 98, 100, 101), 3),
        ({10}, (18, 20, 36, 45), 5, (49, 50, 52, 53), 3),
        ({29, 37, 41}, (4, 5, 10, 20), 3, (20, 25, 40, 45), 4),
        (set(), (4, 5, 10, 20), 3, (25, 29, 37, 41), 3),
    ]
    exceptions = set()
    for classes, low, j, high, h in rows:
        assert max(low) <= min(high)
        assert all(1 <= a <= 101 and represented_as_integer(a) for a in low + high)
        assert j in (3, 4, 5) and h in (3, 4, 5)
        pattern([Fraction(1, a) for a in reversed(low)], j)
        pattern(high, h)
        used = {core(a) for a in low + high}
        if classes:
            assert not used.intersection(classes)
            exceptions.update(classes)
        else:
            assert used <= exceptions

    def valuation(n, p):
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        return v

    offsets = (4, 5, 10, 20)
    assert len({(valuation(a, 2) % 3, valuation(a, 5) % 2) for a in offsets}) == 4
    density = (1-Fraction(1, 2)) / (1-Fraction(1, 8))
    density *= (1-Fraction(1, 5)) / (1-Fraction(1, 25))
    assert density / max(offsets) == Fraction(1, 42)
    print("Five rows, four distinct valuation pairs and the factor 1/42 checked.")


if __name__ == "__main__":
    check()
