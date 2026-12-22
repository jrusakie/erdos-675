"""Independent finite checks for the two papers on Erdős problem 675.

Run with Python 3.10+ and no third-party packages.  All assertions are
integer or rational identities.  They are checks of illustrative cases,
not substitutes for the asymptotic arguments in the papers.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, prod
import unittest


def subsets(indices):
    for size in range(len(indices) + 1):
        for subset in combinations(indices, size):
            yield frozenset(subset)


def primes_up_to(n):
    return [p for p in range(2, n + 1)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def two_squares(n):
    return any(isqrt(n - x*x)**2 == n - x*x for x in range(isqrt(n) + 1))


def squarefree(n):
    return all(n % (p*p) != 0 for p in primes_up_to(isqrt(n)))


def two_ranges(z, w, r):
    upper = sum((-1)**j * comb(z, j) for j in range(r + 1))
    lower = upper - comb(z, r + 1)
    return upper, lower, lower - upper*w


class PowerFree(unittest.TestCase):
    def test_signed_weight(self):
        for r, z, w in product(range(0, 12, 2), range(32), range(5)):
            upper, lower, score = two_ranges(z, w, r)
            self.assertLessEqual(lower, int(z == 0))
            self.assertGreaterEqual(upper, int(z == 0))
            self.assertLessEqual(score, int(z == 0 and w == 0))
            self.assertLessEqual(int(z == 0) - score, comb(z, r+1) + upper*w)

    def test_equal_lift_mask(self):
        # Nonzero local shifts at small primes test the general formulation.
        for n in (16, 29, 100, 203):
            x = isqrt(n)
            base = [a for a in range(1, n+1)
                    if all((a+17) % (p*p) for p in primes_up_to(x))]
            h = next(a for a in base if gcd(a+17, factorial(x)) == 1)
            for p in primes_up_to(n):
                if p <= x:
                    continue
                q = p*p
                target = (3*n + 4*p - 1)//(4*p) + 2
                if target >= p:  # small cases before the asymptotic threshold
                    continue
                bad = {(h-a) % q for a in base if (h-a) % p}
                mask = set(bad)
                chi_sum = 0
                for r in range(1, p):
                    lifts = range(r, q, p)
                    good = [i for i in lifts if i not in bad]
                    add = target - (p-len(good))
                    self.assertGreaterEqual(add, 0)
                    mask.update(good[:add])
                    surviving = sum(i not in mask for i in lifts)
                    self.assertEqual(surviving, p-target)
                    chi_sum += surviving * (1 if pow(r, (p-1)//2, p) == 1 else -1)
                self.assertEqual(chi_sum, 0)
                self.assertLessEqual(bad, mask)

    def test_orthogonal_weight(self):
        costs = (2, 3, 5, 7, 11)
        indices = tuple(range(len(costs)))
        rho = [Q(3, 5), Q(1, 2), Q(2, 7), Q(1, 13), Q(1, 37)]
        odds = [r/(1-r) for r in rho]
        all_sets = list(subsets(indices))
        z = {s: prod(odds[i] for i in s) for s in all_sets}
        probability = {a: prod(ri if i in a else 1-ri
                               for i, ri in enumerate(rho)) for a in all_sets}
        self.assertEqual(sum(probability.values()), 1)
        for limit in range(sum(costs)+1):
            family = {s for s in all_sets if sum(costs[i] for i in s) <= limit}
            boundary = [{s for s in family if s | {i} not in family}
                        for i in indices]
            value = {}
            for hits in all_sets:
                terms = {s: prod(-1 if i in hits else odds[i] for i in s)
                         for s in family}
                value[hits] = sum(terms.values())
                for i in hits:
                    self.assertEqual(value[hits], sum(terms[s] for s in boundary[i]))
            weight = sum(z[s] for s in family)
            self.assertEqual(value[frozenset()], weight)
            integral = {a: probability[a] * value[a]**2 for a in all_sets}
            self.assertEqual(sum(integral.values()), weight)
            for i, ri in enumerate(rho):
                self.assertEqual(sum(integral[a] for a in all_sets if i in a),
                                 ri * sum(z[s] for s in boundary[i]))
                for s in boundary[i]:
                    self.assertTrue(limit - costs[i] < sum(costs[j] for j in s) <= limit)

    def test_first_squarefree_returns(self):
        first = {}
        prime = set(primes_up_to(5000))
        initial = [squarefree(a) for a in range(1, 51)]
        values = [False] + [squarefree(n) for n in range(1, 5051)]
        for t in range(1, 5000):
            for i, v in enumerate(initial, start=1):
                if values[t+i] != v:
                    break
                first.setdefault(i, t)
                if t+1 in prime:
                    self.assertTrue(values[t+1])
        self.assertEqual(first[3], 4)
        self.assertEqual(first[49], 2376)
        self.assertNotIn(50, first)
        self.assertEqual([squarefree(44100+a) for a in range(1, 51)], initial)


class SumOfSquares(unittest.TestCase):
    def test_pell_family(self):
        x, y = 1, 0
        for _ in range(20):
            x, y = 33*x + 136*y, 8*x + 33*y
            self.assertEqual(x*x-17*y*y, 1)
            if x % 17 != 1:
                continue
            c = (x-1)//17
            t = 36*y*y
            points = {1: (1, 6*y), 2: (x+y, x-y), 4: (2, 6*y),
                      5: (6*c+2, 24*c+1), 8: (6*c-2, 24*c+2), 9: (3, 6*y)}
            for a, (u, v) in points.items():
                self.assertEqual(t+a, u*u+v*v)
            for a in {3, 6, 7}:
                self.assertIn((t+a) % 8, (3, 6, 7))
        self.assertEqual(t % 8, 0)

    def test_pell_periods(self):
        for m in range(1, 100):
            x, y = 1 % m, 0
            for _ in range(m*m):
                x, y = (33*x+136*y) % m, (8*x+33*y) % m
                if (x, y) == (1 % m, 0):
                    break
            self.assertEqual((x, y), (1 % m, 0))

    def test_inert_witnesses(self):
        for p in primes_up_to(127):
            if p % 4 != 3:
                continue
            values = [set() for _ in range(p)]
            for u, v in product(range(p+1), repeat=2):
                m = u*u + v*v
                if 0 < m <= p*p:
                    values[m % p].add(m)
            self.assertEqual(values[0], {p*p})
            self.assertTrue(all(len(s) >= 2 for s in values[1:]))

    def test_gaussian_polynomial(self):
        # Fourier transform of |x|^(2j) exp(-3 |x|²) in two dimensions,
        # after factoring out (pi/3) exp(-u), is j! L_j(u) / 3^j.
        coeffs = [1, 2, -3]
        transform = [sum(Q(v * factorial(j) * comb(j, k) * (-1)**k,
                           3**j * factorial(k)) for j, v in enumerate(coeffs))
                     for k in range(3)]
        self.assertEqual(transform, [Q(1), Q(2, 3), Q(-1, 3)])
        self.assertEqual(sum(v * 3**k for k, v in enumerate(transform)), 0)
        # Integral on [a, infinity), divided by exp(-a).
        def tail(a):
            return sum(v * factorial(k) * sum(Q(a**j, factorial(j)) for j in range(k+1))
                       for k, v in enumerate(transform))
        self.assertEqual(tail(0), 1)
        self.assertEqual(tail(3), -2)

    def test_return_word(self):
        self.assertEqual([a for a in range(1, 10) if two_squares(a)],
                         [1, 2, 4, 5, 8, 9])


if __name__ == "__main__":
    unittest.main(verbosity=2)
