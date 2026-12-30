"""Bounded prime-power test for sigma(sigma(n)) = 5 n. Standard Python + python-flint."""

import sys
from collections import Counter
from functools import lru_cache
from math import isqrt, prod
from time import monotonic

from flint import fmpz


@lru_cache(maxsize=100000)
def contribution(p, e):
    v = p**e
    s = (p * v - 1) // (p - 1)
    factors = tuple((int(q), int(t)) for q, t in fmpz(s).factor())
    assert s == prod(q**t for q, t in factors)
    assert all(q > 1 and t > 0 and fmpz(q).is_prime() for q, t in factors)
    return v, s, factors


def close(seeds, bound, stats, terminals):
    # Track the fixed valuations and the valuations needed on opposite sides.
    fixed = {}
    # One 5 in sigma(m) can be supplied by the multiplier.
    need = {(0, 5): -1}

    def step(j, p, e, num, den):
        k = (j, p)
        assert k not in fixed and (e <= 1 or p**e <= bound)
        v, s, items = contribution(p, e)
        fixed[k] = e
        for q, t in items:
            u = 1 - j, q
            need[u] = need.get(u, 0) + t
        walk(num * s, den * v)
        for q, t in items:
            u = 1 - j, q
            need[u] -= t
            if need[u] == 0 and u != (0, 5):
                del need[u]
        del fixed[k]

    def walk(num, den):
        if len(fixed) < len(seeds):
            step(*seeds[len(fixed)], num, den)
            return
        stats["nodes"] += 1
        hi, low = 5 * den, num
        if low > hi:
            stats["ratio"] += 1
            return
        nextkey = None
        weight = 0
        for key, e in need.items():
            if e <= 0:
                continue
            if key in fixed:
                if fixed[key] < e:
                    stats["excess"] += 1
                    return
            else:
                p = key[1]
                v = p**e
                if e > 1 and v > bound:
                    stats["size"] += 1
                    return
                low *= (p * v - 1) // (p - 1)
                hi *= v
                if low > hi:
                    stats["ratio"] += 1
                    return
                if v > weight:
                    weight = v
                    nextkey = key
        if nextkey is None:
            terms = tuple(sorted((i, p, e) for (i, p), e in fixed.items() if e))
            terminals.add(terms)
            stats["terminal"] += 1
            return
        j, p = nextkey
        e = need[nextkey]
        while e <= 1 or weight <= bound:
            step(j, p, e, num, den)
            weight *= p
            e += 1

    walk(1, 1)


def small_primes(n):
    a = bytearray([1]) * (n + 1)
    for p in range(2, n + 1):
        if a[p]:
            yield p
            for j in range(p * p, n + 1, p):
                a[j] = 0


def extra(q):
    for p in small_primes(isqrt(isqrt(q))):
        if p % 5 == 1:
            e = 4
            while p**e <= q:
                yield ((0, 2, 0), (1, 2, 0), (1, p, e))
                e += 10


def odd(q):
    # n = 3x, m = 8y. y is a square, 3 does not divide x.
    for p in small_primes(isqrt(isqrt(q))):
        if p == 2:
            continue
        for j in (0, 1):
            if j == 0 and p == 3:
                continue
            e = 1
            while p**e <= q:
                if e % 2 == 0 or (j == 0 and p % 4 == 1 and e % 4 == 1):
                    yield ((0, 2, 0), (1, 2, 3), (0, 3, 1), (j, p, e))
                e += 1


def check(bound):
    t = monotonic()
    assert bound >= 16
    r = range(bound.bit_length())
    first = (((0, 2, a), (1, 2, b)) for a in r for b in r)
    for name, seeds, expected in [
        ("two", first, {(), ((0, 3, 1), (1, 2, 3))}),
        ("five", extra(bound), set()),
        ("odd", odd(bound), set()),
    ]:
        stats, terms = Counter(), set()
        for seq in seeds:
            stats["seeds"] += 1
            close(seq, bound, stats, terms)
        print(
            bound,
            name,
            sorted(stats.items()),
            len(terms),
            "time",
            round(monotonic() - t, 3),
            flush=True,
        )
        if terms != expected:
            print(
                "extra",
                len(terms - expected),
                sorted(terms - expected)[:5],
                "missing",
                expected - terms,
                flush=True,
            )
            raise RuntimeError("unexpected terminal")
    print(contribution.cache_info())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for n in sys.argv[1:]:
        check(10 ** int(n))
