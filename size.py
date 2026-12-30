"""Exact test through a bound on n by descent to partially assigned divisors.

Run with python3 -B size.py 60. Requires python-flint.
"""

import sys
from collections import Counter
from functools import lru_cache
from math import gcd, prod
from time import monotonic

from flint import fmpz


@lru_cache(maxsize=50000)
def split(r):
    pairs = tuple((int(p), int(e)) for p, e in fmpz(r).factor())
    assert all(e > 0 and p >= 2 and fmpz(p).is_prime() for p, e in pairs)
    assert prod(p**e for p, e in pairs) == r
    return pairs


def small_bound(maximum):
    # If all primes are > L, there are at most t distinct prime occurrences
    # counting the two residual integers separately.
    limit = 3
    while True:
        power = 1
        t = 0
        while power * (limit + 1) <= 5 * maximum**2:
            power *= limit + 1
            t += 1
        if (limit + 1) ** t < 2 * limit**t:
            return limit, t
        limit += 1


def check(maximum, multiplier=5):
    assert 2 <= multiplier <= 5
    start = monotonic()
    limit, t = small_bound(maximum)
    small = [p for p in range(3, limit + 1, 2) if fmpz(p).is_prime()]
    counts = Counter()
    residual = Counter()
    solutions = set()
    bound = (maximum, multiplier * maximum)

    # Keep the partial divisors and their divisor sums. Every assigned
    # prime power has the exact valuation on its side.
    def descend(u, sig):
        counts["nodes"] += 1
        if (
            sig[0] > bound[1]
            or sig[1] > bound[1]
            or sig[0] * sig[1] > multiplier * u[0] * u[1]
        ):
            counts["ratio"] += 1
            return
        # sigma(b) | k*n, sigma(a) | m. Cancel what the partial values supply.
        need = (sig[1] // gcd(sig[1], multiplier * u[0]), sig[0] // gcd(sig[0], u[1]))
        for i in (0, 1):
            if gcd(need[i], 2 * u[i]) != 1 or u[i] * need[i] > bound[i]:
                counts["capacity"] += 1
                return
        # Once sigma(u[i]) supplies the exact power of 2 in the other
        # argument, the missing factor on side i must be a square.
        square = (
            (u[1] // gcd(u[1], sig[0])) % 2 == 1,
            (multiplier * u[0] // gcd(multiplier * u[0], sig[1])) % 2 == 1,
        )

        def extend(i, p, e):
            v = p**e
            # q includes the other required prime powers, so v*q
            # is a lower bound once p^e is replaced by v.
            q = (u[i] * need[i]) // v if need[i] > 1 else u[i]
            inc = 2 if square[i] else 1
            if inc == 2 and e % 2:
                v *= p
            step = p**inc
            while v * q <= bound[i]:
                newu = list(u)
                news = list(sig)
                newu[i] *= v
                news[i] *= (p * v - 1) // (p - 1)
                descend(newu, news)
                v *= step

        if max(need) != 1:
            i = int(need[1] >= need[0])
            # The minimum possible exponents give a lower bound for the
            # final ratio. Branch on the largest of these exact powers.
            best = (0, 0, 0, 0)
            numerator, denominator = sig[0] * sig[1], multiplier * u[0] * u[1]
            for j in (i, 1 - i):
                if need[j] == 1:
                    continue
                val = u[j]
                for p, e in split(need[j]):
                    m = e + int(square[j] and e % 2 == 1)
                    v = p**m
                    val *= v
                    numerator *= (p * v - 1) // (p - 1)
                    denominator *= v
                    if numerator > denominator or val > bound[j]:
                        counts["required"] += 1
                        return
                    best = max(best, (v, p, e, j))
            _, p, e, i = best
            extend(i, p, e)
        elif sig[0] == u[1] and sig[1] == multiplier * u[0]:
            counts["solved"] += 1
            solutions.add(u[0])
        else:
            # An integer quotient >1 means that some remaining prime is small.
            residual[tuple(u)] += 1
            for p in small:
                for i in (0, 1):
                    if u[i] % p:
                        extend(i, p, 1)

    for a in range(bound[0].bit_length()):
        for b in range(bound[1].bit_length()):
            descend([2**a, 2**b], [2 ** (a + 1) - 1, 2 ** (b + 1) - 1])
        if a % 10 == 0:
            print(
                "partial",
                a,
                counts["nodes"],
                len(residual),
                round(monotonic() - start, 3),
                flush=True,
            )
    print(
        "bound",
        maximum,
        "k",
        multiplier,
        "L,t",
        limit,
        t,
        counts,
        "residuals",
        len(residual),
        residual.most_common(3),
        "hits",
        len(solutions),
        sorted(solutions)[:25],
        "seconds",
        round(monotonic() - start, 3),
        flush=True,
    )
    return solutions


def controls():
    b = 10000
    ss = [0] * (5 * b + 1)
    for p in range(1, len(ss)):
        for j in range(p, len(ss), p):
            ss[j] += p
    for k in range(2, 6):
        target = {j for j in range(1, b + 1) if ss[j] <= k * b and ss[ss[j]] == k * j}
        assert check(b, k) == target


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    controls()
    for n in sys.argv[1:]:
        assert not check(10 ** int(n))
