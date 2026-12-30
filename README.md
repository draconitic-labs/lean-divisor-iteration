# Two iterations of the sum of divisors

Write $\sigma(n)$ for the sum of all positive divisors of $n$. Consider the [existence question](https://lefttosolve.com/p/Superperfect.twoFivePerfect) for a **positive** integer $n$ with
$$m=\sigma(n),\qquad \sigma(m)=5n.$$

Two finite searches give necessary conditions.

* $n>10^{60}$.
* One of $n,m$ has an exact prime power $p^e$ with $e\ge2$ and $p^e>10^{26}$. There is no size limit on either number in this second test. The primes occurring to exponent one are unrestricted.

Existence remains open here. [Cohen and te Riele](https://ir.cwi.nl/pub/10355/10355D.pdf) tabulated such numbers through $10^9$ in 1996 and conjectured that multiplier five never occurs. [Twice.lean](Twice.lean) proves the small-prime, divisibility, and parity lemmas for the search. The enumerations run separately in Python.

## Extending partial divisors

For a multiplier $k$ write
$$
 n=ax,\quad m=by,\quad \gcd(a,x)=\gcd(b,y)=1.
$$
Assign a prime on one side by specifying its **full** exponent there. A prime may occur on both sides. Start with both exponents of 2, allowing zero. Thus $x,y$ are odd. Multiplicativity gives
$$
 \sigma(a)\sigma(x)=by,\qquad \sigma(b)\sigma(y)=kax.
$$
It follows that
$$
 d_0=\frac{\sigma(b)}{\gcd(\sigma(b),ka)}\mid x,\qquad
 d_1=\frac{\sigma(a)}{\gcd(\sigma(a),b)}\mid y.
$$
Reject if an assigned exponent is already too low. For any required power $p^e$ on either side we can branch on the exact exponent $f\ge e$. For a bound on $n$ we have $n\le B$ and $m\le kB$ since $m\le\sigma(m)$. In particular $ad_0\le B$, $bd_1\le kB$.

Two further checks reduce the branching.

1. The product of the ratios $\sigma(p^f)/p^f$ across both sides must equal $k$. Each ratio increases with $f$. Reject if the assigned powers together with the minimum required powers already give a larger product.
2. When $b/\gcd(\sigma(a),b)$ is odd, so is $\sigma(x)$, by cancellation in the first equation. Every prime of $x$ must then have even exponent, since an odd prime raised to an odd exponent has even divisor sum. Use the same argument for $y$ when $ka/\gcd(\sigma(b),ka)$ is odd.

## When no new power is forced

Suppose $d_0=d_1=1$. Check for a solution with $x=y=1$. In any other solution the residual product
$$
 \frac{\sigma(x)\sigma(y)}{xy}
 =\frac{b}{\sigma(a)}\frac{ka}{\sigma(b)}
$$
is an integer strictly greater than one. If the right side equals one there can be no such extension.

Take $k\le5$. Choose positive integers $L,t$ satisfying
$$
 (L+1)^{t+1}>5B^2,\qquad (L+1)^t<2L^t.
$$
If all remaining primes exceed $L$, at most $t$ distinct primes occur, counting the two sides separately, because $xy\le 5B^2$. Each contributes a factor at most $(L+1)/L$. The residual product would then be less than two. Therefore try every odd prime at most $L$ on each side where still available, starting at exponent one. Overlap between branches is harmless.

At $B=10^{60}$ use $L=88$, $t=61$. The lemma `Twice.branch60` includes the explicit power inequalities. The search visited 190,063 nodes. Only $(a,b)=(1,1),(3,8)$ exhausted the required powers, and neither led to a solution. As a control, for $B=10^4$ the program first compares with direct divisor sums for $k=2,3,4,5$, including ten positive instances.

## Bounding the powers instead

Assume $k=5$ and every exact power with exponent at least two on either side is at most $Q$. Keep the required valuations directly, subtracting one from the requirement for 5 on the $n$ side. At a missing requirement $p^e$, try all $f\ge e$ for which $f=1$ or $p^f\le Q$. Unused primes are left unspecified. Stop a branch as soon as no requirement remains. These terminal pairs need not solve the equations.

For $Q=10^{26}$ starting with the two exponents of 2 leaves precisely two terminal pairs. It suffices to extend each pair in all ways allowed by the following arguments. Both extensions below give zero terminals.

### Both numbers odd

For the terminal $(1,1)$ both numbers are odd, hence both are squares. Some exact $p^e$ in $m$ must supply a 5 in $\sigma(m)$. For $p=5$ the divisor sum is $1$ modulo 5. For $p$ congruent to $2,3,4$ modulo 5 the order modulo 5 is even, so $p^{e+1}$ cannot be 1 modulo 5. This leaves $p\equiv1\bmod 5$, $e+1\equiv0\bmod 5$. Thus $e=4,14,24,\ldots$ and $p\le Q^{1/4}$. Try all such powers in $m$.

### The pair $(3,8)$

Here $n=3x$, $m=8y$, $x,y$ odd, $3\nmid x$, and
$$\sigma(x)=2y,\qquad \sigma(y)=x.$$
Thus $y$ is a square. Exactly one prime power $p^e$ in $x$ has odd exponent. It has $p\equiv e\equiv1\bmod 4$. Indeed $p+1$ divides the divisor sum for odd $e$, which rules out $p\equiv3\bmod 4$, and now that sum is $e+1$ modulo 4.

Some prime in $xy$ must be at most $Q^{1/4}$. Otherwise 3 divides neither $x$ nor $y$ and all exponents are at most three. The exceptional exponent must be one, and every other exponent is two. Each prime dividing $x=\sigma(y)$ divides some $q^2+q+1$ with $q$ prime, so $q$ has order three modulo that prime. Thus the prime is 1 modulo 3. Such a prime cannot occur squared in $x$, since then $3\mid\sigma(x)=2y$. Thus $x$ is prime. It follows from $\sigma(y)=x$ that $y$ is a single prime square $q^2$. Now $q^2+q+2=2q^2$ forces $q=2$, a contradiction. Try every small odd prime on either side with the indicated restrictions. The program permits 3 on the $y$ side.

| Initial information | Seeds | Nodes | Distinct terminals |
| --- | ---: | ---: | ---: |
| Powers of 2 | 7,569 | 367,753 | 2 |
| Both odd, supplying a 5 | 56,913 | 245,916 | 0 |
| Extending $(3,8)$ | 1,037,421 | 8,068,687 | 0 |

## Reproduction

Run from the project directory. The tests used Python 3.14.11, python-flint 0.9.0 and Lean 4.36.0.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0
.venv/bin/python -B size.py 60
.venv/bin/python -B powers.py 26

lake exe cache get
lake build
lake env lean Audit.lean
```

Arguments are decimal exponents. Keep Python assertions enabled. Both programs use exact integers and check each returned factorization by multiplication and primality tests. For a smaller trial use `size.py 24` and `powers.py 12`. The power test reports any change to the two expected first-stage terminals.
