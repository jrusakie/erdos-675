"""Finite verifications for 'Nine is sharp for rational Pell identities'.
Run with Python 3.10+ and no external packages. No randomization or databases.
"""
from functools import lru_cache
from itertools import product
from math import gcd, isqrt

POSITIONS = (1, 2, 4, 5, 8, 9, 10)


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


def sf_divisors(n):
    """The positive squarefree divisors of n by trial division."""
    a = [1]
    p = 2
    while p * p <= n:
        if n % p == 0:
            a += [d * p for d in a]
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        a += [d * n for d in a]
    return a


@lru_cache(None)
def squares(m):
    return {i*i % m for i in range(m)}


def split_case(s, low, high, h, m):
    sq = squares(m)
    for v in {h*x % m for x in sq}:
        for u in range(m):
            if gcd(u, v, m) != 1:
                continue
            if (all(s*h*k*(v-k*u) % m in sq for k in low)
                    and all(h*(k*u-v) % m in sq for k in high)):
                raise ArithmeticError((s, low, high, h, m, u, v))


def check_splits():
    for s, m in [(1, 8), (2, 11), (5, 8), (10, 16)]:
        row = [k for k in POSITIONS if isqrt(k*s)**2 != k*s]
        counts = []
        for i in range(len(row)):
            low, high = row[:i], row[i:]
            options = sf_divisors(gcd(*high))
            for h in options:
                split_case(s, low, high, h, m)
            counts.append(len(options))
        print("class", s, "mod", m, "cases by cut", counts)
    split_case(1, [], [4, 5, 8, 9, 10], 1, 3)


def candidates(a, b):
    for u, v in product(sf_divisors(a*b), sf_divisors(a*(b-a))):
        w = u*v // gcd(u, v)**2
        if b*(b-a) % w == 0:
            for sign in (-1, 1):
                yield (sign*u, sign*v, w)


def passes(a, b, delta, m):
    r, s, t = [{d*k % m for k in squares(m)} for d in delta]
    return any(gcd(x, z, m) == 1 and (x+a*z) % m in s and (x+b*z) % m in t
               for x, z in product(r, squares(m)))


def group_order(a, b, p):
    require(all(p % k for k in range(2, isqrt(p)+1)), p)
    require(a*b*(b-a) % p, (a, b, p))
    return 1 + sum((x*(x+a)*(x+b) - y*y) % p == 0
                   for x, y in product(range(p), repeat=2))


def check_curves():
    for a, b, counts, orders in [
        (30, 150, [128, 52, 13, 6, 4], (4, 8, 16)),
        (10, 64, [32, 13, 10, 5, 4], (12, 12, 16)),
        (5, 15, [32, 8, 4, 4, 4], (4, 8, 12)),
        (10, 30, [64, 26, 13, 6, 4], (4, 16, 16)),
        (5, 32, [16, 6, 4, 4, 4], (12, 12, 12)),
    ]:
        ds = set(candidates(a, b))
        sizes = [len(ds)]
        for m in (8, 9, 16, 25):
            ds = {d for d in ds if passes(a, b, d, m)}
            sizes.append(len(ds))
        actual = tuple(group_order(a, b, p) for p in (7, 11, 13))
        print((a, b), sizes, actual, sorted(ds))
        require(len(ds) == 4 and orders == actual, (a, b, sizes, actual))
        require(sizes == counts, sizes)
    # Eight distinct points outside E[2] exhaust the remaining places.
    for x in (-20, -8, 4, 40):
        n = x*(x+5)*(x+32)
        require(n > 0 and isqrt(n)**2 == n, (x, n))


if __name__ == "__main__":
    check_splits()
    check_curves()
