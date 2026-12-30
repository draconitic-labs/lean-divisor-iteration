module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# A small remaining prime for two iterates of the divisor sum

The variables a,b are exact partial divisors of the two arguments.
Their remaining factors x,y need not be coprime to one another.
-/

@[expose] public section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Twice

variable {a b x y k p t L : ℕ}

theorem sigma_lower (hx : 0 < x) : x ≤ σ 1 x := by
  rw [sigma_one_apply]
  exact single_le_sum (f := fun n => n) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self x hx.ne')

theorem sigma_strict (hx : 1 < x) : x < σ 1 x := by
  have h : x ≠ 0 := by omega
  have sub : ({1,x} : Finset ℕ) ⊆ x.divisors := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hz
    · exact Nat.one_mem_divisors.mpr h
    · exact mem_singleton.mp hz ▸ Nat.mem_divisors_self x h
  have hl := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => n)
    sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hx.ne), sum_singleton] at hl
  rw [sigma_one_apply]
  omega

/-- A prime greater than L increases the ratio by at most (L+1)/L. -/
theorem geometric (hp : L < p) (e : ℕ) :
    L * ∑ i ∈ range (e+1), p^i ≤ (L+1)*p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, mul_add, add_mul L 1, one_mul]
    have h : (L+1)*p^e ≤ p^(e+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hp
    omega

theorem ratio (hx : 0 < x) (hp : ∀ p ∈ x.primeFactors, L < p) :
    L^x.primeFactors.card * σ 1 x ≤ (L+1)^x.primeFactors.card * x := by
  have he : ∏ p ∈ x.primeFactors, (L * ∑ i ∈ range (x.factorization p+1), p^i) ≤
      ∏ p ∈ x.primeFactors, (L+1)*p^x.factorization p :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hm => geometric (hp p hm) _
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,
    ← Nat.prod_primeFactors_pow_factorization hx.ne',← Nat.sum_divisors hx.ne',
    ← sigma_one_apply] at he
  exact he

theorem count (hx : 0 < x) (hp : ∀ p ∈ x.primeFactors, L < p) :
    (L+1)^x.primeFactors.card ≤ x := by
  have h : ∏ _p ∈ x.primeFactors, (L+1) ≤ ∏ p ∈ x.primeFactors, p :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _) hp
  rw [prod_const] at h
  exact h.trans (Nat.le_of_dvd hx x.prod_primeFactors_dvd)

theorem small_prime (hx : 0 < x) (hy : 0 < y) (hL : 0 < L)
    (hsize : x*y < (L+1)^(t+1)) (hcut : (L+1)^t < 2*L^t)
    (h : 2*(x*y) ≤ σ 1 x * σ 1 y) :
    ∃ p : ℕ, p.Prime ∧ p ≤ L ∧ (p ∣ x ∨ p ∣ y) := by
  by_contra! no
  have px : ∀ p ∈ x.primeFactors, L < p := by
    intro p hm
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    by_contra! he
    exact (no p hp he).1 hd
  have py : ∀ p ∈ y.primeFactors, L < p := by
    intro p hm
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    by_contra! he
    exact (no p hp he).2 hd
  let r := x.primeFactors.card + y.primeFactors.card
  have len : r ≤ t := by
    have u := (Nat.mul_le_mul (count hx px) (count hy py)).trans_lt hsize
    rw [← pow_add] at u
    by_contra! e
    exact u.not_ge (Nat.pow_le_pow_right (by omega) e)
  have hr : 2*L^r ≤ (L+1)^r := by
    apply le_of_mul_le_mul_right _ (Nat.mul_pos hx hy)
    calc
      2*L^r*(x*y) = L^r*(2*(x*y)) := by ring
      _ ≤ L^r*(σ 1 x * σ 1 y) := Nat.mul_le_mul_left _ h
      _ = L^x.primeFactors.card * σ 1 x * (L^y.primeFactors.card * σ 1 y) := by
        rw [show r = x.primeFactors.card + y.primeFactors.card from rfl, pow_add]; ring
      _ ≤ _ := (Nat.mul_le_mul (ratio hx px) (ratio hy py)).trans (by
        rw [show r = x.primeFactors.card + y.primeFactors.card from rfl, pow_add]; exact le_of_eq (by ring))
  apply hcut.not_ge
  calc
    2*L^t = 2*L^r*L^(t-r) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le len]
    _ ≤ (L+1)^r*(L+1)^(t-r) := Nat.mul_le_mul hr (Nat.pow_le_pow_left (by omega) _)
    _ = (L+1)^t := by rw [← pow_add, Nat.add_sub_of_le len]

/-- The two divisibility checks at a terminal node force an integer
product of the abundancies of the remaining factors. -/
theorem remaining (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hc : a.Coprime x) (hd : b.Coprime y)
    (hm : σ 1 (a*x) = b*y) (hn : σ 1 (b*y) = k*(a*x))
    (hu : σ 1 a ∣ b) (hv : σ 1 b ∣ k*a)
    (hne : 1 < x ∨ 1 < y) :
    2*(x*y) ≤ σ 1 x * σ 1 y := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, hu, mul_assoc] at hm
  rw [isMultiplicative_sigma.map_mul_of_coprime hd, ← mul_assoc, hv, mul_assoc] at hn
  have eqx := Nat.eq_of_mul_eq_mul_left (sigma_pos_iff.mpr ha) hm
  have eqy := Nat.eq_of_mul_eq_mul_left (sigma_pos_iff.mpr hb) hn
  have eq : σ 1 x * σ 1 y = u*v*(x*y) := by rw [eqx,eqy]; ring
  have gt : x*y < σ 1 x * σ 1 y := by
    rcases hne with h | h
    · exact (Nat.mul_lt_mul_of_pos_right (sigma_strict h) hy).trans_le
        (Nat.mul_le_mul_left _ (sigma_lower hy))
    · exact (Nat.mul_lt_mul_of_pos_left (sigma_strict h) hx).trans_le
        (Nat.mul_le_mul_right _ (sigma_lower hx))
  rw [eq] at gt ⊢
  have h2 : 2 ≤ u*v := by
    by_contra! e
    have h := Nat.mul_le_mul_right (x*y) (show u*v ≤ 1 by omega)
    rw [one_mul] at h
    omega
  exact Nat.mul_le_mul_right _ h2

theorem branch (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hc : a.Coprime x) (hd : b.Coprime y)
    (hm : σ 1 (a*x) = b*y) (hn : σ 1 (b*y) = k*(a*x))
    (hu : σ 1 a ∣ b) (hv : σ 1 b ∣ k*a) (hne : 1 < x ∨ 1 < y)
    (hL : 0 < L) (hsize : x*y < (L+1)^(t+1)) (hcut : (L+1)^t < 2*L^t) :
    ∃ p : ℕ, p.Prime ∧ p ≤ L ∧ (p ∣ x ∨ p ∣ y) :=
  small_prime hx hy hL hsize hcut (remaining ha hb hx hy hc hd hm hn hu hv hne)

/-- An incomplete terminal through the explicit test bound has a
remaining prime at most 88. The two sides may share primes. -/
theorem branch60 (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hc : a.Coprime x) (hd : b.Coprime y)
    (hm : σ 1 (a*x) = b*y) (hn : σ 1 (b*y) = 5*(a*x))
    (hu : σ 1 a ∣ b) (hv : σ 1 b ∣ 5*a) (hne : 1 < x ∨ 1 < y)
    (hsize : a*x ≤ 10^60) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 88 ∧ (p ∣ x ∨ p ∣ y) := by
  have lx : x ≤ 10^60 := le_trans (Nat.le_mul_of_pos_left _ ha) hsize
  have ly : y ≤ 5 * 10^60 := calc
    y ≤ b*y := Nat.le_mul_of_pos_left _ hb
    _ ≤ σ 1 (b*y) := sigma_lower (Nat.mul_pos hb hy)
    _ = _ := hn
    _ ≤ _ := Nat.mul_le_mul_left _ hsize
  apply branch (t := 61) ha hb hx hy hc hd hm hn hu hv hne (by decide)
  · exact (Nat.mul_le_mul lx ly).trans_lt (by decide +kernel)
  · decide +kernel

theorem cancel {u v w z : ℕ} (hu : 0 < u) (h : u*w = v*z) :
    (u / u.gcd v)*w = (v / u.gcd v)*z := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left v hu)
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), h]

theorem forced {u v w z : ℕ} (hu : 0 < u) (h : u*w = v*z) :
    u / u.gcd v ∣ z := by
  apply (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left v hu)).dvd_of_dvd_mul_left
  exact ⟨w, (cancel hu h).symm⟩

theorem forced_odd {u v w z : ℕ} (hu : 0 < u) (h : u*w = v*z)
    (hz : Odd z) (hodd : Odd (v / u.gcd v)) : Odd w := by
  have H := hodd.mul hz
  rw [← cancel hu h] at H
  exact (Nat.odd_mul.mp H).2

theorem sigma_even {e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : Odd e) :
    Even (σ 1 (p^e)) := by
  obtain ⟨r,rfl⟩ := he
  rw [sigma_one_apply_prime_pow hp]
  induction r with
  | zero => simp [sum_range_succ, hodd]
  | succ r ih =>
    rw [show 2*(r+1)+1+1 = 2*r+1+1+1+1 by omega, sum_range_succ, sum_range_succ, add_assoc]
    exact ih.add (hodd.pow.add_odd hodd.pow)

theorem even_exponent {e v : ℕ} (hp : p.Prime) (hodd : Odd p) (h : (p^e).Coprime v)
    (hs : Odd (σ 1 (p^e * v))) : Even e := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h] at hs
  rcases Nat.even_or_odd e with he | he
  · exact he
  exact False.elim ((Nat.not_odd_iff_even.mpr (sigma_even hp hodd he)) (Nat.odd_mul.mp hs).1)

end Twice
