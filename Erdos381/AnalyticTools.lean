module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Analytic & Combinatorial Engines for Erdős Problem #381

This module provides three self-contained, stock-Mathlib number-theoretic and analytic engines
used in the formalization of Erdős (1944) and Nicolas (1971) on the counting function $Q(x)$ of
highly composite numbers:

1. **Dirichlet Diophantine Approximation Engine:**
   Real-exponent rational approximation forms (`dirichlet_approx_int`, `dirichlet_approx_int_le`,
   `dirichlet_approx_nat`, `dirichlet_approx_nat_le`, `dirichlet_approx_pos_nat`,
   `dirichlet_approx_pos_nat_le_self`, and `log_three_halves_div_log_two_bounds` for
   Erdős 1944, Eq. (1)).
2. **Chebyshev Interval Prime Density & Short-Interval Pigeonhole Engine:**
   Explicit and asymptotic lower bounds on prime log-sums and prime counts in $(X, 5X]$ via
   `Chebyshev.theta` (`sum_log_primesInIoc_five_mul_ge`, `card_primes_Ioc_five_mul_ge`), together
   with the finite-partition sum-pigeonhole lemma yielding dense short-interval prime clusters
   `exists_short_interval_prime_cluster` and `exists_short_interval_prime_cluster_rpow`.
3. **Ramanujan–Nicolas Superior Highly Composite Envelope & Benefit Decomposition:**
   Local prime factor gain `localGain`, optimal exponent `optExp`, discrete concavity and
   step-increment sign characterization, finiteness of prime support (`p ≤ ⌊2 ^ (1 / ε)⌋₊`),
   global maximization of `d(n) / n^ε` by `superiorHCN ε` (`le_superiorHCN_objective`), and
   Nicolas's non-negative additive benefit decomposition `benefit ε n`.
-/

@[expose] public section

open Finset Filter Real
open scoped ArithmeticFunction.sigma Chebyshev

namespace Erdos381

/-!
## 1. Dirichlet Diophantine Approximation Lemma (Erdős 1944, Eq. (1))
-/

/-- **Dirichlet Diophantine Approximation (strict integer form):**
For every `δ : ℝ` and every `N : ℕ` with `1 ≤ N`, there exist `s : ℕ` and `t : ℤ` such that
`1 ≤ s`, `s ≤ N`, and `|(s : ℝ) * δ - (t : ℝ)| < 1 / (N : ℝ)`. -/
theorem dirichlet_approx_int (δ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ s : ℕ, ∃ t : ℤ, 1 ≤ s ∧ s ≤ N ∧ |(s : ℝ) * δ - (t : ℝ)| < 1 / (N : ℝ) := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (by omega)
  obtain ⟨j, s, hs_pos, hs_le, happrox⟩ :=
    Real.exists_pi_nat_abs_mul_sub_lt (fun _ : Fin 1 => δ) hN_pos
  rw [pow_one] at hs_le
  exact ⟨s, j 0, hs_pos, hs_le, happrox 0⟩

/-- **Dirichlet Diophantine Approximation (non-strict integer form):**
For every `δ : ℝ` and every `N : ℕ` with `1 ≤ N`, there exist `s : ℕ` and `t : ℤ` such that
`1 ≤ s`, `s ≤ N`, and `|(s : ℝ) * δ - (t : ℝ)| ≤ 1 / (N : ℝ)`. -/
theorem dirichlet_approx_int_le (δ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ s : ℕ, ∃ t : ℤ, 1 ≤ s ∧ s ≤ N ∧ |(s : ℝ) * δ - (t : ℝ)| ≤ 1 / (N : ℝ) := by
  obtain ⟨s, t, hs1, hsN, hlt⟩ := dirichlet_approx_int δ hN
  exact ⟨s, t, hs1, hsN, hlt.le⟩

/-- **Dirichlet Diophantine Approximation (non-negative real, natural numerator `t : ℕ`):**
For every `δ ≥ 0` and `N ≥ 1`, there exist `s, t : ℕ` with `1 ≤ s ≤ N` and
`|(s : ℝ) * δ - (t : ℝ)| < 1 / (N : ℝ)`. -/
theorem dirichlet_approx_nat {δ : ℝ} (hδ : 0 ≤ δ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ s t : ℕ, 1 ≤ s ∧ s ≤ N ∧ |(s : ℝ) * δ - (t : ℝ)| < 1 / (N : ℝ) := by
  obtain ⟨s, t, hs1, hsN, hlt⟩ := dirichlet_approx_int δ hN
  have hN1 : (1 : ℝ) / (N : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_le_one_of_le₀ this (by positivity)
  have hsδ : 0 ≤ (s : ℝ) * δ := by positivity
  have ht_gt : (-1 : ℝ) < (t : ℝ) := by
    have h1 := (abs_lt.mp hlt).2
    linarith
  have ht_nonneg : 0 ≤ t := by
    have : (-1 : ℤ) < t := by exact_mod_cast ht_gt
    omega
  refine ⟨s, t.toNat, hs1, hsN, ?_⟩
  have hcast : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg ht_nonneg
  rwa [hcast]

/-- **Dirichlet Diophantine Approximation (non-strict natural numerator form):**
For every `δ ≥ 0` and `N ≥ 1`, there exist `s, t : ℕ` with `1 ≤ s ≤ N` and
`|(s : ℝ) * δ - (t : ℝ)| ≤ 1 / (N : ℝ)`. -/
theorem dirichlet_approx_nat_le {δ : ℝ} (hδ : 0 ≤ δ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ s t : ℕ, 1 ≤ s ∧ s ≤ N ∧ |(s : ℝ) * δ - (t : ℝ)| ≤ 1 / (N : ℝ) := by
  obtain ⟨s, t, hs1, hsN, hlt⟩ := dirichlet_approx_nat hδ hN
  exact ⟨s, t, hs1, hsN, hlt.le⟩

/-- **Dirichlet Diophantine Approximation with positive `s, t ≥ 1` (Erdős 1944, Eq. (1)):**
When `1 / (N : ℝ) ≤ δ` and `1 ≤ N`, the integer `t` in Dirichlet's theorem is automatically at
least `1`. -/
theorem dirichlet_approx_pos_nat {δ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hδN : 1 / (N : ℝ) ≤ δ) :
    ∃ s t : ℕ, 1 ≤ s ∧ s ≤ N ∧ 1 ≤ t ∧ |(s : ℝ) * δ - (t : ℝ)| < 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hδ : 0 ≤ δ := le_trans (by positivity) hδN
  obtain ⟨s, t, hs1, hsN, hlt⟩ := dirichlet_approx_nat hδ hN
  have ht1 : 1 ≤ t := by
    by_contra! ht0
    have ht_zero : t = 0 := by omega
    subst ht_zero
    simp only [Nat.cast_zero, sub_zero] at hlt
    have hs_one : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hge : 1 / (N : ℝ) ≤ (s : ℝ) * δ :=
      calc 1 / (N : ℝ) ≤ 1 * δ := by simpa using hδN
        _ ≤ (s : ℝ) * δ := mul_le_mul_of_nonneg_right hs_one hδ
    have habs : (s : ℝ) * δ = |(s : ℝ) * δ| := (abs_of_nonneg (by positivity)).symm
    linarith
  exact ⟨s, t, hs1, hsN, ht1, hlt⟩

/-- Bounded-exponent refinement of `dirichlet_approx_pos_nat` for `δ ∈ [1 / N, 1]`, giving
`1 ≤ s ≤ N` and `1 ≤ t ≤ s`. -/
theorem dirichlet_approx_pos_nat_le_self {δ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hδN : 1 / (N : ℝ) ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ s t : ℕ, 1 ≤ s ∧ s ≤ N ∧ 1 ≤ t ∧ t ≤ s ∧ |(s : ℝ) * δ - (t : ℝ)| < 1 / (N : ℝ) := by
  obtain ⟨s, t, hs1, hsN, ht1, hlt⟩ := dirichlet_approx_pos_nat hN hδN
  have hN1 : (1 : ℝ) / (N : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_le_one_of_le₀ this (by positivity)
  have hts : t ≤ s := by
    have hlow := (abs_lt.mp hlt).1
    have hsδ : (s : ℝ) * δ ≤ (s : ℝ) := by
      calc (s : ℝ) * δ ≤ (s : ℝ) * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
        _ = (s : ℝ) := mul_one _
    have ht_lt : (t : ℝ) < ((s + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have : t < s + 1 := by exact_mod_cast ht_lt
    omega
  exact ⟨s, t, hs1, hsN, ht1, hts, hlt⟩

/-- The Erdős (1944) exponent `δ = log (3 / 2) / log 2` satisfies `1 / 2 < δ < 1`. -/
theorem log_three_halves_div_log_two_bounds :
    (1 : ℝ) / 2 < Real.log (3 / 2) / Real.log 2 ∧ Real.log (3 / 2) / Real.log 2 < 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog2, one_mul]
    have hlt : Real.log 2 < Real.log ((3 / 2 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith
  · rw [div_lt_one hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-!
## 2. Chebyshev Interval Prime Counting & Short-Interval Pigeonhole Engine
-/

/-- The `Finset` of prime numbers `p` lying in the real half-open interval `(a, b]`
(defined for `0 ≤ a` via `(Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime`). -/
noncomputable def primesInIoc (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

/-- Membership in `primesInIoc a b` for `0 ≤ a` and `0 ≤ b` corresponds exactly to
`p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b`. -/
theorem mem_primesInIoc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ primesInIoc a b ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  simp only [primesInIoc, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hap, hpb⟩, hp⟩
    have hap' : ¬ (p ≤ ⌊a⌋₊) := not_le.mpr hap
    rw [Nat.le_floor_iff ha] at hap'
    exact ⟨hp, lt_of_not_ge hap', (Nat.le_floor_iff hb).mp hpb⟩
  · rintro ⟨hp, hap, hpb⟩
    have hap' : ¬ ((p : ℝ) ≤ a) := not_le.mpr hap
    rw [← Nat.le_floor_iff ha] at hap'
    exact ⟨⟨lt_of_not_ge hap', (Nat.le_floor_iff hb).mpr hpb⟩, hp⟩

/-- On natural endpoints `M, N : ℕ`, `primesInIoc M N` coincides with `(Ioc M N).filter Nat.Prime`. -/
@[simp]
theorem primesInIoc_natCast (M N : ℕ) :
    primesInIoc (M : ℝ) (N : ℝ) = (Finset.Ioc M N).filter Nat.Prime := by
  simp [primesInIoc]

/-- Monotonicity of `primesInIoc` under interval inclusion when `0 ≤ a' ≤ a` and `0 ≤ b ≤ b'`. -/
theorem primesInIoc_subset {a' a b b' : ℝ} (ha' : 0 ≤ a') (hb : 0 ≤ b)
    (haa : a' ≤ a) (hbb : b ≤ b') :
    primesInIoc a b ⊆ primesInIoc a' b' := by
  intro p hp
  rw [mem_primesInIoc (le_trans ha' haa) hb] at hp
  rw [mem_primesInIoc ha' (le_trans hb hbb)]
  exact ⟨hp.1, lt_of_le_of_lt haa hp.2.1, le_trans hp.2.2 hbb⟩

/-- The sum of `Real.log p` over primes `p ∈ (a, b]` (`a ≤ b`) equals `θ b - θ a`. -/
theorem sum_log_primesInIoc_eq_theta_sub {a b : ℝ} (hab : a ≤ b) :
    ∑ p ∈ primesInIoc a b, Real.log (p : ℝ) = θ b - θ a := by
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hunion : Finset.Ioc 0 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = Finset.Ioc 0 ⌊b⌋₊ :=
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hfl
  have hdisj : Disjoint (Finset.Ioc 0 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) :=
    Finset.Ioc_disjoint_Ioc_of_le (le_refl _)
  have hfunion :
      (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ primesInIoc a b =
        (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime := by
    rw [primesInIoc, ← Finset.filter_union, hunion]
  have hfdisj : Disjoint ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime) (primesInIoc a b) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum :
      θ a + ∑ p ∈ primesInIoc a b, Real.log (p : ℝ) = θ b := by
    simp only [Chebyshev.theta]
    rw [← Finset.sum_union hfdisj, hfunion]
  linarith

/-- **Chebyshev Constant-Ratio Log-Sum Lower Bound on `(X, 5 * X]`:**
For all `X ≥ 600000`, the primes in `(X, 5 * X]` satisfy
`X ≤ ∑ p ∈ primesInIoc X (5 * X), Real.log p`. -/
theorem sum_log_primesInIoc_five_mul_ge {X : ℝ} (hX : 600000 ≤ X) :
    X ≤ ∑ p ∈ primesInIoc X (5 * X), Real.log (p : ℝ) := by
  rw [sum_log_primesInIoc_eq_theta_sub (by linarith)]
  set y : ℝ := 5 * X
  have hy_pos : 0 < y := by positivity
  have hy1 : 1 ≤ y := by linarith
  set u : ℝ := y ^ ((1 : ℝ) / 4)
  have hu_nonneg : 0 ≤ u := by positivity
  have hu2_eq : u ^ (2 : ℕ) = √y := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
    norm_num
  have hu4_eq : u ^ (4 : ℕ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
    norm_num
  have hu41 : (41 : ℝ) ≤ u := by
    by_contra! hlt
    have hpow : u ^ (4 : ℕ) < (41 : ℝ) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hlt hu_nonneg (by decide)
    rw [hu4_eq] at hpow
    linarith
  have hlogy : Real.log y ≤ 4 * u := by
    have h := Real.log_le_rpow_div hy_pos.le (ε := (1 : ℝ) / 4) (by norm_num)
    have : y ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) = 4 * u := by ring
    linarith
  have hlogy2 : Real.log (y + 2) ≤ Real.log 2 + 4 * u := by
    have hle : y + 2 ≤ 2 * y := by linarith
    have h1 : Real.log (y + 2) ≤ Real.log (2 * y) := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) hy_pos.ne'] at h1
    linarith
  have hsqrty : 2 * √y * Real.log y ≤ 8 * u ^ (3 : ℕ) := by
    have hsqrt_nonneg : 0 ≤ 2 * √y := by positivity
    calc 2 * √y * Real.log y ≤ 2 * √y * (4 * u) :=
          mul_le_mul_of_nonneg_left hlogy hsqrt_nonneg
      _ = 2 * u ^ (2 : ℕ) * (4 * u) := by rw [hu2_eq]
      _ = 8 * u ^ (3 : ℕ) := by ring
  have htheta_low : (y - 1) * Real.log 2 - Real.log (y + 2) - 2 * √y * Real.log y ≤ θ y :=
    Chebyshev.theta_ge' hy1
  have htheta_high : θ X ≤ 2 * Real.log 2 * X := by
    have h := Chebyshev.theta_le_log4_mul_x (x := X) (by linarith)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rwa [hlog4] at h
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hu_sq : 41 * u ≤ u ^ (2 : ℕ) := by nlinarith
  have hu_cu : 41 * u ^ (2 : ℕ) ≤ u ^ (3 : ℕ) := by nlinarith [sq_nonneg u]
  have hu_qu : 41 * u ^ (3 : ℕ) ≤ u ^ (4 : ℕ) := by
    have : 0 ≤ u ^ (3 : ℕ) := by positivity
    nlinarith
  have hpoly : 2 + 4 * u + 8 * u ^ (3 : ℕ) ≤ (1 / 5 : ℝ) * u ^ (4 : ℕ) := by
    linarith
  have hX_eq : X = (1 / 5 : ℝ) * u ^ (4 : ℕ) := by
    rw [hu4_eq]
    dsimp [y]
    ring
  have h3log2 : (1 : ℝ) * X ≤ (3 * Real.log 2 - 1) * X := by
    nlinarith
  linarith

/-- Sharper `Real.log (5 * X)` version of `card_primes_Ioc_five_mul_ge`: for `X ≥ 600000`,
the interval `(X, 5 * X]` contains at least `X / Real.log (5 * X)` primes. -/
theorem card_primes_Ioc_five_mul_ge_div_log_five_mul {X : ℝ} (hX : 600000 ≤ X) :
    X / Real.log (5 * X) ≤ (#(primesInIoc X (5 * X)) : ℝ) := by
  have hlog5X : 0 < Real.log (5 * X) := Real.log_pos (by linarith)
  rw [div_le_iff₀ hlog5X]
  calc X ≤ ∑ p ∈ primesInIoc X (5 * X), Real.log (p : ℝ) :=
        sum_log_primesInIoc_five_mul_ge hX
    _ ≤ ∑ _p ∈ primesInIoc X (5 * X), Real.log (5 * X) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hp_prime, _, hple⟩ := (mem_primesInIoc (by linarith) (by linarith)).mp hp
        exact Real.log_le_log (by exact_mod_cast hp_prime.pos) hple
    _ = (#(primesInIoc X (5 * X)) : ℝ) * Real.log (5 * X) := by
        simp

/-- **Chebyshev Constant-Ratio Prime Count Lower Bound (`card_primes_Ioc_five_mul_ge`):**
For all `X ≥ 600000`, `#(primesInIoc X (5 * X)) ≥ (1 / 2) * X / Real.log X`. -/
theorem card_primes_Ioc_five_mul_ge {X : ℝ} (hX : 600000 ≤ X) :
    (1 / 2 : ℝ) * X / Real.log X ≤ (#(primesInIoc X (5 * X)) : ℝ) := by
  have hlog5X_pos : 0 < Real.log (5 * X) := Real.log_pos (by linarith)
  have h5X_le_sq : 5 * X ≤ X ^ (2 : ℕ) := by nlinarith
  have hlog5X_le : Real.log (5 * X) ≤ 2 * Real.log X := by
    calc Real.log (5 * X) ≤ Real.log (X ^ (2 : ℕ)) :=
          Real.log_le_log (by linarith) h5X_le_sq
      _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
  calc (1 / 2 : ℝ) * X / Real.log X
      = X / (2 * Real.log X) := by ring
    _ ≤ X / Real.log (5 * X) :=
        div_le_div_of_nonneg_left (by linarith) hlog5X_pos hlog5X_le
    _ ≤ (#(primesInIoc X (5 * X)) : ℝ) :=
        card_primes_Ioc_five_mul_ge_div_log_five_mul hX

/-- Natural-endpoint specialization of `card_primes_Ioc_five_mul_ge`: for `N : ℕ` with
`600000 ≤ N`, `(Ioc N (5 * N)).filter Nat.Prime` has at least `(1 / 2) * N / Real.log N` primes. -/
theorem card_primes_Ioc_five_mul_nat_ge {N : ℕ} (hN : 600000 ≤ N) :
    (1 / 2 : ℝ) * (N : ℝ) / Real.log (N : ℝ) ≤
      (#((Finset.Ioc N (5 * N)).filter Nat.Prime) : ℝ) := by
  have hX : (600000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h := card_primes_Ioc_five_mul_ge hX
  have heq : primesInIoc (N : ℝ) (5 * (N : ℝ)) = (Finset.Ioc N (5 * N)).filter Nat.Prime := by
    rw [show (5 : ℝ) * (N : ℝ) = ((5 * N : ℕ) : ℝ) by push_cast; ring, primesInIoc_natCast]
  rwa [heq] at h

/-- Asymptotic (`atTop`) form of `card_primes_Ioc_five_mul_ge`. -/
theorem eventually_card_primes_Ioc_five_mul_ge :
    ∀ᶠ X : ℝ in atTop, (1 / 2 : ℝ) * X / Real.log X ≤ (#(primesInIoc X (5 * X)) : ℝ) := by
  filter_upwards [eventually_ge_atTop (600000 : ℝ)] with X hX
  exact card_primes_Ioc_five_mul_ge hX

/-- Discrete interval covering lemma: for any sequence `b : ℕ → ℕ` and any `M : ℕ`,
`Ioc (b 0) (b M)` is covered by the union of `Ioc (b i) (b (i + 1))` over `i ∈ range M`. -/
theorem Ioc_subset_biUnion_range (b : ℕ → ℕ) (M : ℕ) :
    Finset.Ioc (b 0) (b M) ⊆
      (Finset.range M).biUnion (fun i => Finset.Ioc (b i) (b (i + 1))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    intro p hp
    rw [Finset.mem_Ioc] at hp
    rw [Finset.mem_biUnion]
    rcases le_or_gt p (b M) with hle | hgt
    · have hp' : p ∈ Finset.Ioc (b 0) (b M) := Finset.mem_Ioc.mpr ⟨hp.1, hle⟩
      obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp (ih hp')
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hpi⟩
    · exact ⟨M, Finset.mem_range.mpr (Nat.lt_succ_self M), Finset.mem_Ioc.mpr ⟨hgt, hp.2⟩⟩

/-- **Short-Interval Prime Cluster Pigeonhole Lemma (Equal `M`-Partition Form):**
Partitioning `(X, 5 * X]` (`X ≥ 600000`) into `M ≥ 1` equal subintervals of width
`W = 4 * X / M`, there exists `y` such that `[y, y + W] ⊆ [X, 5 * X]` (and `(y, y + W] ⊆ (X, 5 * X]`)
and `(y, y + W]` contains at least `(1 / 8) * W / Real.log X` primes. -/
theorem exists_short_interval_prime_cluster {X : ℝ} (hX : 600000 ≤ X) {M : ℕ} (hM : 1 ≤ M) :
    let W : ℝ := 4 * X / (M : ℝ)
    ∃ y : ℝ, X ≤ y ∧ y + W ≤ 5 * X ∧
      (1 / 8 : ℝ) * W / Real.log X ≤ (#(primesInIoc y (y + W)) : ℝ) := by
  intro W
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hW_nonneg : 0 ≤ W := by
    dsimp [W]
    positivity
  let a : ℕ → ℝ := fun i => X + (i : ℝ) * W
  have ha0 : a 0 = X := by simp [a]
  have haM : a M = 5 * X := by
    dsimp [a, W]
    rw [mul_div_cancel₀ _ hM_pos.ne']
    ring
  have ha_succ : ∀ i : ℕ, a (i + 1) = a i + W := by
    intro i
    dsimp [a]
    push_cast
    ring
  have hcov :
      primesInIoc X (5 * X) ⊆
        (Finset.range M).biUnion (fun i => primesInIoc (a i) (a i + W)) := by
    intro p hp
    simp only [primesInIoc, Finset.mem_filter] at hp
    have hcov_nat := Ioc_subset_biUnion_range (fun i => ⌊a i⌋₊) M
    rw [ha0, haM] at hcov_nat
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp (hcov_nat hp.1)
    rw [Finset.mem_biUnion]
    refine ⟨i, hi, ?_⟩
    rw [← ha_succ i]
    exact Finset.mem_filter.mpr ⟨hpi, hp.2⟩
  have hcard_nat :
      #(primesInIoc X (5 * X)) ≤
        ∑ i ∈ Finset.range M, #(primesInIoc (a i) (a i + W)) :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hcard_real :
      (#(primesInIoc X (5 * X)) : ℝ) ≤
        ∑ i ∈ Finset.range M, (#(primesInIoc (a i) (a i + W)) : ℝ) := by
    exact_mod_cast hcard_nat
  have hsum_target :
      ∑ _i ∈ Finset.range M, ((1 / 8 : ℝ) * W / Real.log X) =
        (1 / 2 : ℝ) * X / Real.log X := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [W]
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    field_simp [hM_ne]
    ring
  have hsum_le :
      ∑ _i ∈ Finset.range M, ((1 / 8 : ℝ) * W / Real.log X) ≤
        ∑ i ∈ Finset.range M, (#(primesInIoc (a i) (a i + W)) : ℝ) := by
    rw [hsum_target]
    exact (card_primes_Ioc_five_mul_ge hX).trans hcard_real
  have hne : (Finset.range M).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le hne hsum_le
  have hi_lt : i < M := Finset.mem_range.mp hi
  have hi1_le : (i : ℝ) + 1 ≤ (M : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hi_lt)
  refine ⟨a i, ?_, ?_, hle⟩
  · dsimp [a]
    have : 0 ≤ (i : ℝ) * W := by positivity
    linarith
  · calc a i + W = X + ((i : ℝ) + 1) * W := by dsimp [a]; ring
      _ ≤ X + (M : ℝ) * W := by gcongr
      _ = 5 * X := haM

/-- **Short-Interval Prime Cluster Lemma (Fractional-Power Width `y ^ θ` Form):**
For any exponent `θ ∈ (0, 1)` and any `X ≥ 600000`, there exists `y ∈ [X, 5 * X]` such that
the short interval `(y, y + y ^ θ]` contains at least `(1 / 80) * y ^ θ / Real.log y` primes. -/
theorem exists_short_interval_prime_cluster_rpow {θ_exp : ℝ} (hθ0 : 0 < θ_exp) (hθ1 : θ_exp < 1)
    {X : ℝ} (hX : 600000 ≤ X) :
    ∃ y : ℝ, X ≤ y ∧ y ≤ 5 * X ∧
      (1 / 80 : ℝ) * y ^ θ_exp / Real.log y ≤ (#(primesInIoc y (y + y ^ θ_exp)) : ℝ) := by
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hXθ_pos : 0 < X ^ θ_exp := Real.rpow_pos_of_pos hX_pos θ_exp
  have hXθ_le_X : X ^ θ_exp ≤ X := by
    calc X ^ θ_exp ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hθ1.le
      _ = X := Real.rpow_one X
  let M : ℕ := ⌊4 * X / X ^ θ_exp⌋₊ + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨y, hyX, hyW5X, hcluster⟩ := exists_short_interval_prime_cluster hX hM1
  set W : ℝ := 4 * X / (M : ℝ)
  have hW_pos : 0 < W := by
    dsimp [W]
    positivity
  have hy5X : y ≤ 5 * X := by linarith
  have hM_gt : 4 * X / X ^ θ_exp < (M : ℝ) := by
    dsimp [M]
    push_cast
    exact Nat.lt_floor_add_one (4 * X / X ^ θ_exp)
  have hW_lt_Xθ : W < X ^ θ_exp := by
    dsimp [W]
    rw [div_lt_iff₀ hM_pos]
    have := (div_lt_iff₀ hXθ_pos).mp hM_gt
    linarith
  have hXθ_le_yθ : X ^ θ_exp ≤ y ^ θ_exp :=
    Real.rpow_le_rpow hX_pos.le hyX hθ0.le
  have hW_le_yθ : W ≤ y ^ θ_exp := le_trans hW_lt_Xθ.le hXθ_le_yθ
  have hsub : primesInIoc y (y + W) ⊆ primesInIoc y (y + y ^ θ_exp) :=
    primesInIoc_subset (by linarith) (by linarith) (le_refl y) (by linarith)
  have hcard_mono : (#(primesInIoc y (y + W)) : ℝ) ≤ (#(primesInIoc y (y + y ^ θ_exp)) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h4_le : 4 ≤ 4 * X / X ^ θ_exp := by
    rw [le_div_iff₀ hXθ_pos]
    linarith
  have hM_le : (M : ℝ) ≤ 8 * X / X ^ θ_exp := by
    have hfl : (⌊4 * X / X ^ θ_exp⌋₊ : ℝ) ≤ 4 * X / X ^ θ_exp :=
      Nat.floor_le (by positivity)
    have hM_eq : (M : ℝ) = (⌊4 * X / X ^ θ_exp⌋₊ : ℝ) + 1 := by
      dsimp [M]
      push_cast
      rfl
    calc (M : ℝ) ≤ 4 * X / X ^ θ_exp + 4 * X / X ^ θ_exp := by linarith
      _ = 8 * X / X ^ θ_exp := by ring
  have hW_ge_Xθ : (1 / 2 : ℝ) * X ^ θ_exp ≤ W := by
    dsimp [W]
    rw [le_div_iff₀ hM_pos]
    have h1 : (1 / 2 : ℝ) * X ^ θ_exp * (M : ℝ) ≤
        (1 / 2 : ℝ) * X ^ θ_exp * (8 * X / X ^ θ_exp) :=
      mul_le_mul_of_nonneg_left hM_le (by positivity)
    have h2 : (1 / 2 : ℝ) * X ^ θ_exp * (8 * X / X ^ θ_exp) = 4 * X := by
      field_simp [hXθ_pos.ne']
      ring
    linarith
  have hyθ_le : y ^ θ_exp ≤ 5 * X ^ θ_exp := by
    calc y ^ θ_exp ≤ (5 * X) ^ θ_exp := Real.rpow_le_rpow (by linarith) hy5X hθ0.le
      _ = (5 : ℝ) ^ θ_exp * X ^ θ_exp := Real.mul_rpow (by norm_num) hX_pos.le
      _ ≤ (5 : ℝ) ^ (1 : ℝ) * X ^ θ_exp := by
          gcongr
          norm_num
      _ = 5 * X ^ θ_exp := by rw [Real.rpow_one]
  have hW_ge_yθ : (1 / 10 : ℝ) * y ^ θ_exp ≤ W := by linarith
  have hy_pos : 0 < y := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_le_y : Real.log X ≤ Real.log y := Real.log_le_log hX_pos hyX
  refine ⟨y, hyX, hy5X, ?_⟩
  calc (1 / 80 : ℝ) * y ^ θ_exp / Real.log y
      ≤ (1 / 80 : ℝ) * y ^ θ_exp / Real.log X :=
        div_le_div_of_nonneg_left (by positivity) hlogX_pos hlogX_le_y
    _ = (1 / 8 : ℝ) * ((1 / 10 : ℝ) * y ^ θ_exp) / Real.log X := by ring
    _ ≤ (1 / 8 : ℝ) * W / Real.log X := by gcongr
    _ ≤ (#(primesInIoc y (y + W)) : ℝ) := hcluster
    _ ≤ (#(primesInIoc y (y + y ^ θ_exp)) : ℝ) := hcard_mono

/-!
## 3. Ramanujan–Nicolas Superior Highly Composite Envelope & Additive Benefit Decomposition
-/

/-- The local log-objective contribution of prime factor `p ^ k` to `log (σ 0 n) - ε * log n`. -/
noncomputable def localGain (ε : ℝ) (p k : ℕ) : ℝ :=
  Real.log ((k : ℝ) + 1) - ε * (k : ℝ) * Real.log (p : ℝ)

@[simp]
theorem localGain_zero (ε : ℝ) (p : ℕ) : localGain ε p 0 = 0 := by
  simp [localGain]

/-- For any `n ≥ 1`, `Real.log (σ 0 n) = ∑ p ∈ n.primeFactors, Real.log (v_p(n) + 1)`. -/
theorem log_sigma_zero_eq_sum_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    Real.log (σ 0 n : ℝ) = ∑ p ∈ n.primeFactors, Real.log ((n.factorization p : ℝ) + 1) := by
  have hn0 : n ≠ 0 := by omega
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hn0, Nat.cast_prod,
    Real.log_prod (fun p _ => by positivity)]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast
  rfl

/-- For any `n ≥ 1`, `Real.log n = ∑ p ∈ n.primeFactors, v_p(n) * Real.log p`. -/
theorem log_nat_eq_sum_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'

/-- **Additive Prime Decomposition of the Log-Objective:**
For any `ε : ℝ` and any `n ≥ 1`,
`Real.log (σ 0 n) - ε * Real.log n = ∑ p ∈ n.primeFactors, localGain ε p (n.factorization p)`. -/
theorem log_sigma_zero_sub_mul_log_eq_sum (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (σ 0 n : ℝ) - ε * Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, localGain ε p (n.factorization p) := by
  rw [log_sigma_zero_eq_sum_primeFactors hn, log_nat_eq_sum_primeFactors hn,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [localGain]
  ring

/-- The additive decomposition extends unchanged to any finite superset `S ⊇ n.primeFactors`,
since `localGain ε p 0 = 0`. -/
theorem log_sigma_zero_sub_mul_log_eq_sum_of_subset (ε : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    Real.log (σ 0 n : ℝ) - ε * Real.log (n : ℝ) =
      ∑ p ∈ S, localGain ε p (n.factorization p) := by
  rw [log_sigma_zero_sub_mul_log_eq_sum ε hn]
  refine Finset.sum_subset hS fun p _ hpnot => ?_
  have hzero : n.factorization p = 0 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpnot
    exact hpnot
  simp [hzero]

/-- Ramanujan's explicit optimal exponent for prime `p` at parameter `ε > 0`:
`optExp ε p = ⌊1 / (p ^ ε - 1)⌋₊`. -/
noncomputable def optExp (ε : ℝ) (p : ℕ) : ℕ :=
  ⌊1 / ((p : ℝ) ^ ε - 1)⌋₊

theorem rpow_sub_one_pos {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 2 ≤ p) :
    0 < (p : ℝ) ^ ε - 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hr : (1 : ℝ) < (p : ℝ) ^ ε := Real.one_lt_rpow hp1 hε
  linarith

/-- `optExp ε p = 0` whenever `(p : ℝ) ^ ε > 2`. -/
theorem optExp_eq_zero_of_two_lt_rpow {ε : ℝ} {p : ℕ} (h : 2 < (p : ℝ) ^ ε) :
    optExp ε p = 0 := by
  unfold optExp
  rw [Nat.floor_eq_zero]
  rw [div_lt_one (by linarith)]
  linarith

/-- Equivalence `(p : ℝ) ^ ε > 2 ↔ p > 2 ^ (1 / ε)` for `ε > 0` and `p > 0`. -/
theorem two_lt_rpow_iff_rpow_lt {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p) :
    2 < (p : ℝ) ^ ε ↔ (2 : ℝ) ^ (1 / ε) < (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  constructor
  · intro h
    calc (2 : ℝ) ^ (1 / ε)
        < ((p : ℝ) ^ ε) ^ (1 / ε) :=
          Real.rpow_lt_rpow (by norm_num) h (one_div_pos.mpr hε)
      _ = (p : ℝ) ^ (ε * (1 / ε)) := (Real.rpow_mul hp_pos.le _ _).symm
      _ = (p : ℝ) ^ (1 : ℝ) := by rw [mul_one_div_cancel hε.ne']
      _ = (p : ℝ) := Real.rpow_one _
  · intro h
    calc (2 : ℝ)
        = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ = (2 : ℝ) ^ ((1 / ε) * ε) := by rw [one_div_mul_cancel hε.ne']
      _ = ((2 : ℝ) ^ (1 / ε)) ^ ε := Real.rpow_mul (by norm_num) _ _
      _ < (p : ℝ) ^ ε := Real.rpow_lt_rpow (by positivity) h hε

/-- `optExp ε p = 0` whenever `p > (2 : ℝ) ^ (1 / ε)` (`ε > 0`). -/
theorem optExp_eq_zero_of_rpow_lt {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (h : (2 : ℝ) ^ (1 / ε) < (p : ℝ)) :
    optExp ε p = 0 := by
  have hp_pos_real : (0 : ℝ) < (p : ℝ) := lt_trans (by positivity) h
  have hp_pos : 0 < p := by exact_mod_cast hp_pos_real
  exact optExp_eq_zero_of_two_lt_rpow ((two_lt_rpow_iff_rpow_lt hε hp_pos).mpr h)

/-- `optExp ε p = 0` for all `p > ⌊2 ^ (1 / ε)⌋₊` (`ε > 0`). -/
theorem optExp_eq_zero_of_gt_cutoff {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : ⌊(2 : ℝ) ^ (1 / ε)⌋₊ < p) :
    optExp ε p = 0 := by
  have hnot : ¬ (p ≤ ⌊(2 : ℝ) ^ (1 / ε)⌋₊) := not_le.mpr hp
  rw [Nat.le_floor_iff (by positivity)] at hnot
  exact optExp_eq_zero_of_rpow_lt hε (lt_of_not_ge hnot)

/-- Only integers `p ≤ ⌊2 ^ (1 / ε)⌋₊` can have `optExp ε p > 0`. -/
theorem le_cutoff_of_optExp_pos {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hpos : 0 < optExp ε p) :
    p ≤ ⌊(2 : ℝ) ^ (1 / ε)⌋₊ := by
  by_contra! hgt
  have hzero := optExp_eq_zero_of_gt_cutoff hε hgt
  omega

/-- Conversely, for any `2 ≤ p ≤ ⌊2 ^ (1 / ε)⌋₊` (`ε > 0`), `1 ≤ optExp ε p`. -/
theorem one_le_optExp_of_le_cutoff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp2 : 2 ≤ p)
    (hle : p ≤ ⌊(2 : ℝ) ^ (1 / ε)⌋₊) :
    1 ≤ optExp ε p := by
  unfold optExp
  rw [Nat.one_le_floor_iff]
  have hd_pos : 0 < (p : ℝ) ^ ε - 1 := rpow_sub_one_pos hε hp2
  rw [one_le_div hd_pos]
  have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ (1 / ε) := (Nat.le_floor_iff (by positivity)).mp hle
  have hr_le : (p : ℝ) ^ ε ≤ 2 := by
    calc (p : ℝ) ^ ε ≤ ((2 : ℝ) ^ (1 / ε)) ^ ε :=
          Real.rpow_le_rpow (by positivity) hp_le hε.le
      _ = (2 : ℝ) ^ ((1 / ε) * ε) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (1 : ℝ) := by rw [one_div_mul_cancel hε.ne']
      _ = 2 := Real.rpow_one 2
  linarith

/-- Exact support characterization of `optExp ε p` for `p ≥ 2` and `ε > 0`. -/
theorem optExp_pos_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp2 : 2 ≤ p) :
    0 < optExp ε p ↔ p ≤ ⌊(2 : ℝ) ^ (1 / ε)⌋₊ :=
  ⟨le_cutoff_of_optExp_pos hε, fun h => one_le_optExp_of_le_cutoff hε hp2 h⟩

/-- **Step-Increment Identity for `localGain`:**
`localGain ε p (k + 1) - localGain ε p k = Real.log ((k + 2) / (k + 1)) - ε * Real.log p`. -/
theorem localGain_succ_sub (ε : ℝ) (p k : ℕ) :
    localGain ε p (k + 1) - localGain ε p k =
      Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) - ε * Real.log (p : ℝ) := by
  simp only [localGain]
  rw [Real.log_div (by positivity) (by positivity)]
  have hk2 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
  rw [hk2]
  push_cast
  ring

/-- **Strict Concavity of `localGain`:**
The forward step-increment `k ↦ localGain ε p (k + 1) - localGain ε p k` is strictly decreasing. -/
theorem strictAnti_localGain_succ_sub (ε : ℝ) (p : ℕ) :
    StrictAnti (fun k : ℕ => localGain ε p (k + 1) - localGain ε p k) := by
  intro j k hjk
  dsimp
  rw [localGain_succ_sub, localGain_succ_sub]
  have hjk_real : (j : ℝ) + 1 < (k : ℝ) + 1 := by
    have : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
    linarith
  have hinv : 1 / ((k : ℝ) + 1) < 1 / ((j : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) hjk_real
  have hfrac_k : ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) := by
    field_simp
    ring
  have hfrac_j : ((j : ℝ) + 2) / ((j : ℝ) + 1) = 1 + 1 / ((j : ℝ) + 1) := by
    field_simp
    ring
  have hfrac_lt : ((k : ℝ) + 2) / ((k : ℝ) + 1) < ((j : ℝ) + 2) / ((j : ℝ) + 1) := by
    linarith
  have hlog_lt :
      Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) <
        Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) :=
    Real.log_lt_log (by positivity) hfrac_lt
  linarith

/-- **Non-negative Step-Increment Below `optExp`:**
For `ε > 0`, `p ≥ 2`, and `k + 1 ≤ optExp ε p`, `0 ≤ localGain ε p (k + 1) - localGain ε p k`. -/
theorem localGain_succ_sub_nonneg {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp2 : 2 ≤ p)
    {k : ℕ} (hk : k + 1 ≤ optExp ε p) :
    0 ≤ localGain ε p (k + 1) - localGain ε p k := by
  rw [localGain_succ_sub]
  set d : ℝ := (p : ℝ) ^ ε - 1
  have hd_pos : 0 < d := rpow_sub_one_pos hε hp2
  have hk_real : (k : ℝ) + 1 ≤ 1 / d := by
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ (optExp ε p : ℝ) := by exact_mod_cast hk
    have h2 : (optExp ε p : ℝ) ≤ 1 / d := Nat.floor_le (by positivity)
    push_cast at h1
    linarith
  have hd_le : d ≤ 1 / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hd_pos).mp hk_real
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hr_le : (p : ℝ) ^ ε ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
    have hfrac : ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) := by
      field_simp
      ring
    have hpε : (p : ℝ) ^ ε = 1 + d := by dsimp [d]; ring
    linarith
  have hlog : ε * Real.log (p : ℝ) ≤ Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
    rw [← Real.log_rpow hp_pos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hp_pos ε) hr_le
  linarith

/-- **Strictly Negative Step-Increment At and Above `optExp`:**
For `ε > 0`, `p ≥ 2`, and `optExp ε p ≤ k`, `localGain ε p (k + 1) - localGain ε p k < 0`. -/
theorem localGain_succ_sub_neg {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp2 : 2 ≤ p)
    {k : ℕ} (hk : optExp ε p ≤ k) :
    localGain ε p (k + 1) - localGain ε p k < 0 := by
  rw [localGain_succ_sub]
  set d : ℝ := (p : ℝ) ^ ε - 1
  have hd_pos : 0 < d := rpow_sub_one_pos hε hp2
  have hk_real : 1 / d < (k : ℝ) + 1 := by
    have h1 : 1 / d < (optExp ε p : ℝ) + 1 := Nat.lt_floor_add_one (1 / d)
    have h2 : (optExp ε p : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hd_gt : 1 / ((k : ℝ) + 1) < d := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hd_pos).mp hk_real
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hr_gt : ((k : ℝ) + 2) / ((k : ℝ) + 1) < (p : ℝ) ^ ε := by
    have hfrac : ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) := by
      field_simp
      ring
    have hpε : (p : ℝ) ^ ε = 1 + d := by dsimp [d]; ring
    linarith
  have hlog : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) < ε * Real.log (p : ℝ) := by
    rw [← Real.log_rpow hp_pos]
    exact Real.log_lt_log (by positivity) hr_gt
  linarith

/-- Monotonicity of `localGain ε p` on `[0, optExp ε p]`. -/
theorem localGain_le_of_le_optExp {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp2 : 2 ≤ p)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ optExp ε p) :
    localGain ε p j ≤ localGain ε p k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : j + m ≤ optExp ε p := by omega
    have hm2 : (j + m) + 1 ≤ optExp ε p := by omega
    have hstep := localGain_succ_sub_nonneg hε hp2 hm2
    have hprev := ih (Nat.le_add_right j m) hm1
    rw [show j + (m + 1) = (j + m) + 1 by omega]
    linarith

/-- Strict anti-monotonicity of `localGain ε p` on `[optExp ε p, ∞)`. -/
theorem localGain_lt_of_optExp_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp2 : 2 ≤ p)
    {j k : ℕ} (hj : optExp ε p ≤ j) (hjk : j < k) :
    localGain ε p k < localGain ε p j := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hjk
  subst hm
  induction m with
  | zero =>
    have hstep := localGain_succ_sub_neg hε hp2 hj
    rw [show j + 0 + 1 = j + 1 by omega]
    linarith
  | succ m ih =>
    have hprev := ih (by omega)
    have hstep := localGain_succ_sub_neg hε hp2 (k := j + m + 1) (by omega)
    rw [show j + (m + 1) + 1 = (j + m + 1) + 1 by omega]
    linarith

/-- **Optimality of `optExp ε p` for `localGain ε p`:**
For every `ε > 0`, `p ≥ 2`, and `k : ℕ`, `localGain ε p k ≤ localGain ε p (optExp ε p)`. -/
theorem localGain_le_optExp {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp2 : 2 ≤ p) (k : ℕ) :
    localGain ε p k ≤ localGain ε p (optExp ε p) := by
  rcases le_or_gt k (optExp ε p) with hle | hgt
  · exact localGain_le_of_le_optExp hε hp2 hle (le_refl _)
  · exact (localGain_lt_of_optExp_le hε hp2 (le_refl _) hgt).le

/-- Non-negativity of the optimal local prime gain `localGain ε p (optExp ε p)`. -/
theorem localGain_optExp_nonneg {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp2 : 2 ≤ p) :
    0 ≤ localGain ε p (optExp ε p) := by
  simpa using localGain_le_optExp hε hp2 0

/-- **Ramanujan's Superior Highly Composite Number `superiorHCN ε`:**
The finite product `∏ p ∈ primesLE ⌊2 ^ (1 / ε)⌋₊, p ^ (optExp ε p)` maximizing `d(n) / n ^ ε`. -/
noncomputable def superiorHCN (ε : ℝ) : ℕ :=
  ∏ p ∈ Nat.primesLE ⌊(2 : ℝ) ^ (1 / ε)⌋₊, p ^ optExp ε p

theorem superiorHCN_pos (ε : ℝ) : 0 < superiorHCN ε :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _

theorem one_le_superiorHCN (ε : ℝ) : 1 ≤ superiorHCN ε :=
  superiorHCN_pos ε

/-- For every prime `p` and every `ε > 0`, the `p`-adic valuation of `superiorHCN ε` is
`optExp ε p`. -/
theorem factorization_superiorHCN_of_prime {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    (superiorHCN ε).factorization p = optExp ε p := by
  unfold superiorHCN
  rw [Nat.factorization_prod_apply
    (fun q hq => (pow_pos (Nat.prime_of_mem_primesLE hq).pos _).ne')]
  have hcongr :
      ∑ q ∈ Nat.primesLE ⌊(2 : ℝ) ^ (1 / ε)⌋₊, (q ^ optExp ε q).factorization p =
        ∑ q ∈ Nat.primesLE ⌊(2 : ℝ) ^ (1 / ε)⌋₊,
          (if q = p then optExp ε q else 0) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(Nat.prime_of_mem_primesLE hq).factorization_pow, Finsupp.single_apply]
  rw [hcongr, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · symm
    rw [Nat.mem_primesLE] at hmem
    have hnotle : ¬ (p ≤ ⌊(2 : ℝ) ^ (1 / ε)⌋₊) := fun hle => hmem ⟨hle, hp⟩
    exact optExp_eq_zero_of_gt_cutoff hε (lt_of_not_ge hnotle)

/-- For `ε > 0`, the prime factors of `superiorHCN ε` are precisely `primesLE ⌊2 ^ (1 / ε)⌋₊`. -/
theorem primeFactors_superiorHCN {ε : ℝ} (hε : 0 < ε) :
    (superiorHCN ε).primeFactors = Nat.primesLE ⌊(2 : ℝ) ^ (1 / ε)⌋₊ := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.mem_primesLE]
  by_cases hp : p.Prime
  · rw [factorization_superiorHCN_of_prime hε hp]
    simp only [hp, and_true, ← Nat.pos_iff_ne_zero]
    exact optExp_pos_iff hε hp.two_le
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp, hp]

/-- Log-objective expansion of `superiorHCN ε`:
`Real.log (σ 0 (superiorHCN ε)) - ε * Real.log (superiorHCN ε) = ∑ p ∈ primesLE ⌊2^(1/ε)⌋₊, localGain ε p (optExp ε p)`. -/
theorem log_objective_superiorHCN {ε : ℝ} (hε : 0 < ε) :
    Real.log (σ 0 (superiorHCN ε) : ℝ) - ε * Real.log (superiorHCN ε : ℝ) =
      ∑ p ∈ Nat.primesLE ⌊(2 : ℝ) ^ (1 / ε)⌋₊, localGain ε p (optExp ε p) := by
  rw [log_sigma_zero_sub_mul_log_eq_sum ε (one_le_superiorHCN ε), primeFactors_superiorHCN hε]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [factorization_superiorHCN_of_prime hε (Nat.prime_of_mem_primesLE hp)]

/-- The finite set of primes supporting either `superiorHCN ε` or `n`. -/
noncomputable def activePrimes (ε : ℝ) (n : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊(2 : ℝ) ^ (1 / ε)⌋₊ ∪ n.primeFactors

theorem prime_of_mem_activePrimes {ε : ℝ} {n p : ℕ} (hp : p ∈ activePrimes ε n) :
    p.Prime := by
  rcases Finset.mem_union.mp hp with h1 | h2
  · exact Nat.prime_of_mem_primesLE h1
  · exact Nat.prime_of_mem_primeFactors h2

/-- Per-prime benefit (non-negative deficit from `optExp ε p`) of `n` at prime `p`. -/
noncomputable def primeBenefit (ε : ℝ) (n p : ℕ) : ℝ :=
  localGain ε p (optExp ε p) - localGain ε p (n.factorization p)

theorem primeBenefit_nonneg {ε : ℝ} (hε : 0 < ε) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ primeBenefit ε n p := by
  unfold primeBenefit
  linarith [localGain_le_optExp hε hp.two_le (n.factorization p)]

theorem primeBenefit_eq_zero_of_notMem_activePrimes {ε : ℝ} (hε : 0 < ε) {n p : ℕ}
    (hp : p.Prime) (hnot : p ∉ activePrimes ε n) :
    primeBenefit ε n p = 0 := by
  simp only [activePrimes, Finset.mem_union, not_or] at hnot
  obtain ⟨hnot1, hnot2⟩ := hnot
  rw [Nat.mem_primesLE] at hnot1
  have hgt : ⌊(2 : ℝ) ^ (1 / ε)⌋₊ < p := lt_of_not_ge (fun hle => hnot1 ⟨hle, hp⟩)
  have hopt : optExp ε p = 0 := optExp_eq_zero_of_gt_cutoff hε hgt
  have hfac : n.factorization p = 0 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hnot2
    exact hnot2
  simp [primeBenefit, hopt, hfac]

/-- **Nicolas's Benefit Function `benefit ε n`:**
The sum over all active primes of the non-negative local deficits
`localGain ε p (optExp ε p) - localGain ε p (n.factorization p)`. -/
noncomputable def benefit (ε : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ activePrimes ε n, (localGain ε p (optExp ε p) - localGain ε p (n.factorization p))

/-- `benefit ε n` agrees with the sum of per-prime deficits over any finite set of primes `S`
containing `activePrimes ε n`. -/
theorem benefit_eq_sum_of_subset {ε : ℝ} (hε : 0 < ε) (n : ℕ) {S : Finset ℕ}
    (hsub : activePrimes ε n ⊆ S) (hprimes : ∀ p ∈ S, p.Prime) :
    benefit ε n =
      ∑ p ∈ S, (localGain ε p (optExp ε p) - localGain ε p (n.factorization p)) := by
  unfold benefit
  refine Finset.sum_subset hsub fun p hpS hpnot => ?_
  simpa [primeBenefit] using
    primeBenefit_eq_zero_of_notMem_activePrimes hε (hprimes p hpS) hpnot

/-- **Non-negativity of Nicolas's Benefit:**
`benefit ε n` is a sum of non-negative per-prime deficits, hence `0 ≤ benefit ε n`. -/
theorem benefit_nonneg {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 0 ≤ benefit ε n :=
  Finset.sum_nonneg fun _ hp =>
    primeBenefit_nonneg hε n (prime_of_mem_activePrimes hp)

/-- For any finite set of primes `T`, the sum of per-prime deficits over `T` is bounded above by
`benefit ε n`. -/
theorem sum_prime_deficits_le_benefit {ε : ℝ} (hε : 0 < ε) (n : ℕ) {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, (localGain ε p (optExp ε p) - localGain ε p (n.factorization p)) ≤ benefit ε n := by
  have hS_primes : ∀ p ∈ activePrimes ε n ∪ T, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact prime_of_mem_activePrimes h1
    · exact hT p h2
  rw [benefit_eq_sum_of_subset hε n Finset.subset_union_left hS_primes]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun p hp _ =>
    primeBenefit_nonneg hε n (hS_primes p hp)

/-- **Nicolas's Fundamental Benefit Identity:**
For every `ε > 0` and every `n ≥ 1`,
`benefit ε n = (Real.log (σ 0 (superiorHCN ε)) - ε * Real.log (superiorHCN ε)) - (Real.log (σ 0 n) - ε * Real.log n)`. -/
theorem benefit_eq_log_objective_sub {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    benefit ε n =
      (Real.log (σ 0 (superiorHCN ε) : ℝ) - ε * Real.log (superiorHCN ε : ℝ)) -
        (Real.log (σ 0 n : ℝ) - ε * Real.log (n : ℝ)) := by
  have hsub_sup : (superiorHCN ε).primeFactors ⊆ activePrimes ε n := by
    rw [primeFactors_superiorHCN hε]
    exact Finset.subset_union_left
  have hsub_n : n.primeFactors ⊆ activePrimes ε n := Finset.subset_union_right
  rw [log_sigma_zero_sub_mul_log_eq_sum_of_subset ε (one_le_superiorHCN ε) hsub_sup,
    log_sigma_zero_sub_mul_log_eq_sum_of_subset ε hn hsub_n, ← Finset.sum_sub_distrib]
  unfold benefit
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [factorization_superiorHCN_of_prime hε (prime_of_mem_activePrimes hp)]

/-- **Log-Objective Optimality of `superiorHCN ε`:**
For every `ε > 0` and `n ≥ 1`,
`Real.log (σ 0 n) - ε * Real.log n ≤ Real.log (σ 0 (superiorHCN ε)) - ε * Real.log (superiorHCN ε)`. -/
theorem log_objective_le_superiorHCN {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (σ 0 n : ℝ) - ε * Real.log (n : ℝ) ≤
      Real.log (σ 0 (superiorHCN ε) : ℝ) - ε * Real.log (superiorHCN ε : ℝ) := by
  have hben := benefit_nonneg hε n
  rw [benefit_eq_log_objective_sub hε hn] at hben
  linarith

/-- Multiplicative objective relation via `benefit ε n`:
`(σ 0 n) / n ^ ε = ((σ 0 (superiorHCN ε)) / (superiorHCN ε) ^ ε) * Real.exp (-benefit ε n)`. -/
theorem objective_eq_superiorHCN_mul_exp_neg_benefit {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    (σ 0 n : ℝ) / (n : ℝ) ^ ε =
      ((σ 0 (superiorHCN ε) : ℝ) / (superiorHCN ε : ℝ) ^ ε) * Real.exp (-benefit ε n) := by
  have hn0 : n ≠ 0 := by omega
  have hsup0 : superiorHCN ε ≠ 0 := (superiorHCN_pos ε).ne'
  have hσn_pos : (0 : ℝ) < (σ 0 n : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 0 n hn0
  have hσsup_pos : (0 : ℝ) < (σ 0 (superiorHCN ε) : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 0 (superiorHCN ε) hsup0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsup_pos : (0 : ℝ) < (superiorHCN ε : ℝ) := by exact_mod_cast superiorHCN_pos ε
  have hlog_n :
      Real.log ((σ 0 n : ℝ) / (n : ℝ) ^ ε) =
        Real.log (σ 0 n : ℝ) - ε * Real.log (n : ℝ) := by
    rw [Real.log_div hσn_pos.ne' (Real.rpow_pos_of_pos hn_pos ε).ne', Real.log_rpow hn_pos]
  have hlog_sup :
      Real.log ((σ 0 (superiorHCN ε) : ℝ) / (superiorHCN ε : ℝ) ^ ε) =
        Real.log (σ 0 (superiorHCN ε) : ℝ) - ε * Real.log (superiorHCN ε : ℝ) := by
    rw [Real.log_div hσsup_pos.ne' (Real.rpow_pos_of_pos hsup_pos ε).ne',
      Real.log_rpow hsup_pos]
  have hobj_n_pos : 0 < (σ 0 n : ℝ) / (n : ℝ) ^ ε := by positivity
  have hobj_sup_pos : 0 < (σ 0 (superiorHCN ε) : ℝ) / (superiorHCN ε : ℝ) ^ ε := by positivity
  rw [← Real.exp_log hobj_n_pos, ← Real.exp_log hobj_sup_pos, ← Real.exp_add,
    hlog_n, hlog_sup, benefit_eq_log_objective_sub hε hn]
  congr 1
  ring

/-- **Global Envelope Optimality of `superiorHCN ε` (`le_superiorHCN_objective`):**
For every `ε > 0` and every positive integer `n ≥ 1`,
`(σ 0 n : ℝ) / (n : ℝ) ^ ε ≤ (σ 0 (superiorHCN ε) : ℝ) / (superiorHCN ε : ℝ) ^ ε`. -/
theorem le_superiorHCN_objective {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    (σ 0 n : ℝ) / (n : ℝ) ^ ε ≤
      (σ 0 (superiorHCN ε) : ℝ) / (superiorHCN ε : ℝ) ^ ε := by
  rw [objective_eq_superiorHCN_mul_exp_neg_benefit hε hn]
  have hexp_le : Real.exp (-benefit ε n) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [benefit_nonneg hε n]
  have hsup0 : superiorHCN ε ≠ 0 := (superiorHCN_pos ε).ne'
  have hσsup_pos : (0 : ℝ) < (σ 0 (superiorHCN ε) : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 0 (superiorHCN ε) hsup0
  have hsup_pos : (0 : ℝ) < (superiorHCN ε : ℝ) := by exact_mod_cast superiorHCN_pos ε
  have hobj_nonneg : 0 ≤ (σ 0 (superiorHCN ε) : ℝ) / (superiorHCN ε : ℝ) ^ ε := by positivity
  calc ((σ 0 (superiorHCN ε) : ℝ) / (superiorHCN ε : ℝ) ^ ε) * Real.exp (-benefit ε n)
      ≤ ((σ 0 (superiorHCN ε) : ℝ) / (superiorHCN ε : ℝ) ^ ε) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hobj_nonneg
    _ = (σ 0 (superiorHCN ε) : ℝ) / (superiorHCN ε : ℝ) ^ ε := mul_one _

/-- When `σ 0 (superiorHCN ε) ≤ σ 0 n` (in particular whenever `n` is highly composite with
`superiorHCN ε ≤ n`), Nicolas's benefit satisfies
`benefit ε n ≤ ε * (Real.log n - Real.log (superiorHCN ε))`. -/
theorem benefit_le_of_sigma_zero_le {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (hσ : σ 0 (superiorHCN ε) ≤ σ 0 n) :
    benefit ε n ≤ ε * (Real.log (n : ℝ) - Real.log (superiorHCN ε : ℝ)) := by
  rw [benefit_eq_log_objective_sub hε hn]
  have hsup0 : superiorHCN ε ≠ 0 := (superiorHCN_pos ε).ne'
  have hσsup_pos : (0 : ℝ) < (σ 0 (superiorHCN ε) : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 0 (superiorHCN ε) hsup0
  have hlog_le : Real.log (σ 0 (superiorHCN ε) : ℝ) ≤ Real.log (σ 0 n : ℝ) :=
    Real.log_le_log hσsup_pos (by exact_mod_cast hσ)
  linarith

/-- Explicit prime-sum expansion of `Real.log (superiorHCN ε)`. -/
theorem log_superiorHCN_eq_sum (ε : ℝ) :
    Real.log (superiorHCN ε : ℝ) =
      ∑ p ∈ Nat.primesLE ⌊(2 : ℝ) ^ (1 / ε)⌋₊, (optExp ε p : ℝ) * Real.log (p : ℝ) := by
  unfold superiorHCN
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact_mod_cast (pow_pos (Nat.prime_of_mem_primesLE hp).pos _).ne'

/-- Explicit prime-sum expansion of `Real.log (σ 0 (superiorHCN ε))`. -/
theorem log_sigma_zero_superiorHCN_eq_sum {ε : ℝ} (hε : 0 < ε) :
    Real.log (σ 0 (superiorHCN ε) : ℝ) =
      ∑ p ∈ Nat.primesLE ⌊(2 : ℝ) ^ (1 / ε)⌋₊, Real.log ((optExp ε p : ℝ) + 1) := by
  rw [log_sigma_zero_eq_sum_primeFactors (one_le_superiorHCN ε), primeFactors_superiorHCN hε]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [factorization_superiorHCN_of_prime hε (Nat.prime_of_mem_primesLE hp)]

/-- Chebyshev lower bound on `Real.log (superiorHCN ε)` (`ε > 0`):
`θ (2 ^ (1 / ε)) ≤ Real.log (superiorHCN ε)`. -/
theorem theta_le_log_superiorHCN {ε : ℝ} (hε : 0 < ε) :
    θ ((2 : ℝ) ^ (1 / ε)) ≤ Real.log (superiorHCN ε : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE, log_superiorHCN_eq_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primesLE hp
  have hp_le : p ≤ ⌊(2 : ℝ) ^ (1 / ε)⌋₊ := (Nat.mem_primesLE.mp hp).1
  have hopt : (1 : ℝ) ≤ (optExp ε p : ℝ) := by
    exact_mod_cast one_le_optExp_of_le_cutoff hε hp_prime.two_le hp_le
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
  calc Real.log (p : ℝ) = 1 * Real.log (p : ℝ) := (one_mul _).symm
    _ ≤ (optExp ε p : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hopt hlog_nonneg

/-- Per-prime upper bound `(optExp ε p) * Real.log p ≤ 1 / ε` for `ε > 0` and `p ≥ 2`. -/
theorem optExp_mul_log_le_one_div {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp2 : 2 ≤ p) :
    (optExp ε p : ℝ) * Real.log (p : ℝ) ≤ 1 / ε := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hd_pos : 0 < (p : ℝ) ^ ε - 1 := rpow_sub_one_pos hε hp2
  have hexp : ε * Real.log (p : ℝ) + 1 ≤ (p : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos hp_pos, mul_comm (Real.log (p : ℝ)) ε]
    exact Real.add_one_le_exp (ε * Real.log (p : ℝ))
  have hd_ge : ε * Real.log (p : ℝ) ≤ (p : ℝ) ^ ε - 1 := by linarith
  have hfl : (optExp ε p : ℝ) ≤ 1 / ((p : ℝ) ^ ε - 1) :=
    Nat.floor_le (by positivity)
  have hdiv : 1 / ((p : ℝ) ^ ε - 1) ≤ 1 / (ε * Real.log (p : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hd_ge
  have hopt_le : (optExp ε p : ℝ) ≤ 1 / (ε * Real.log (p : ℝ)) := le_trans hfl hdiv
  calc (optExp ε p : ℝ) * Real.log (p : ℝ)
      ≤ (1 / (ε * Real.log (p : ℝ))) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hopt_le hlog_pos.le
    _ = 1 / ε := by
        field_simp [hε.ne', hlog_pos.ne']

/-- Explicit Chebyshev upper bound on `Real.log (superiorHCN ε)` for `ε > 0`:
`Real.log (superiorHCN ε) ≤ 2 * Real.log 4 * 2 ^ (1 / ε) + 2 ^ (1 / (2 * ε)) / ε`. -/
theorem log_superiorHCN_le {ε : ℝ} (hε : 0 < ε) :
    Real.log (superiorHCN ε : ℝ) ≤
      2 * Real.log 4 * (2 : ℝ) ^ (1 / ε) + (2 : ℝ) ^ (1 / (2 * ε)) / ε := by
  set B : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊
  set S : ℕ := ⌊(2 : ℝ) ^ (1 / (2 * ε))⌋₊
  rw [log_superiorHCN_eq_sum]
  have hpt :
      ∀ p ∈ Nat.primesLE B,
        (optExp ε p : ℝ) * Real.log (p : ℝ) ≤
          2 * Real.log (p : ℝ) + (if p ≤ S then 1 / ε else 0) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primesLE hp
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    split_ifs with hle
    · have h1 := optExp_mul_log_le_one_div hε hp_prime.two_le
      linarith
    · have hgt_nat : S < p := lt_of_not_ge hle
      have hnot : ¬ (p ≤ S) := hle
      rw [Nat.le_floor_iff (by positivity)] at hnot
      have hgt_real : (2 : ℝ) ^ (1 / (2 * ε)) < (p : ℝ) := lt_of_not_ge hnot
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have h2_lt : (2 : ℝ) < ((p : ℝ) ^ ε) ^ (2 : ℕ) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ = (2 : ℝ) ^ ((1 / (2 * ε)) * (2 * ε)) := by
              rw [one_div_mul_cancel (by positivity)]
          _ = ((2 : ℝ) ^ (1 / (2 * ε))) ^ (2 * ε) := Real.rpow_mul (by norm_num) _ _
          _ < (p : ℝ) ^ (2 * ε) := Real.rpow_lt_rpow (by positivity) hgt_real (by positivity)
          _ = (p : ℝ) ^ (ε * ((2 : ℕ) : ℝ)) := by congr 1; push_cast; ring
          _ = ((p : ℝ) ^ ε) ^ ((2 : ℕ) : ℝ) := Real.rpow_mul hp_pos.le _ _
          _ = ((p : ℝ) ^ ε) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      have h43_lt : (4 / 3 : ℝ) < (p : ℝ) ^ ε := by
        by_contra! hle43
        have hsq : ((p : ℝ) ^ ε) ^ (2 : ℕ) ≤ (4 / 3 : ℝ) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hle43 2
        linarith
      have hopt_lt3 : optExp ε p < 3 := by
        unfold optExp
        have hd_pos : 0 < (p : ℝ) ^ ε - 1 := by linarith
        rw [Nat.floor_lt (by positivity), div_lt_iff₀ hd_pos]
        push_cast
        linarith
      have hopt_le2 : (optExp ε p : ℝ) ≤ 2 := by
        exact_mod_cast (show optExp ε p ≤ 2 by omega)
      calc (optExp ε p : ℝ) * Real.log (p : ℝ)
          ≤ 2 * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hopt_le2 hlog_nonneg
        _ = 2 * Real.log (p : ℝ) + 0 := (add_zero _).symm
  calc ∑ p ∈ Nat.primesLE B, (optExp ε p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ p ∈ Nat.primesLE B, (2 * Real.log (p : ℝ) + (if p ≤ S then 1 / ε else 0)) :=
        Finset.sum_le_sum hpt
    _ = 2 * (∑ p ∈ Nat.primesLE B, Real.log (p : ℝ)) +
          ∑ p ∈ (Nat.primesLE B).filter (· ≤ S), (1 / ε) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_filter]
    _ ≤ 2 * (Real.log 4 * (2 : ℝ) ^ (1 / ε)) + (2 : ℝ) ^ (1 / (2 * ε)) / ε := by
        have htheta_eq : ∑ p ∈ Nat.primesLE B, Real.log (p : ℝ) = θ ((2 : ℝ) ^ (1 / ε)) :=
          (Chebyshev.theta_eq_sum_primesLE _).symm
        have htheta_le : θ ((2 : ℝ) ^ (1 / ε)) ≤ Real.log 4 * (2 : ℝ) ^ (1 / ε) :=
          Chebyshev.theta_le_log4_mul_x (by positivity)
        have hcard_le : #((Nat.primesLE B).filter (· ≤ S)) ≤ S := by
          calc #((Nat.primesLE B).filter (· ≤ S))
              ≤ #(Finset.Icc 1 S) := by
                refine Finset.card_le_card fun p hp => ?_
                rw [Finset.mem_filter] at hp
                exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp.1).one_le, hp.2⟩
            _ = S := by simp
        have hS_le : (S : ℝ) ≤ (2 : ℝ) ^ (1 / (2 * ε)) := Nat.floor_le (by positivity)
        have htail :
            ∑ _p ∈ (Nat.primesLE B).filter (· ≤ S), (1 / ε) ≤
              (2 : ℝ) ^ (1 / (2 * ε)) / ε := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hcard_real : (#((Nat.primesLE B).filter (· ≤ S)) : ℝ) ≤ (2 : ℝ) ^ (1 / (2 * ε)) :=
            le_trans (by exact_mod_cast hcard_le) hS_le
          calc (#((Nat.primesLE B).filter (· ≤ S)) : ℝ) * (1 / ε)
              ≤ (2 : ℝ) ^ (1 / (2 * ε)) * (1 / ε) :=
                mul_le_mul_of_nonneg_right hcard_real (by positivity)
            _ = (2 : ℝ) ^ (1 / (2 * ε)) / ε := by ring
        rw [htheta_eq]
        linarith
    _ = 2 * Real.log 4 * (2 : ℝ) ^ (1 / ε) + (2 : ℝ) ^ (1 / (2 * ε)) / ε := by ring

private theorem log_one_add_inv_sq_le_log_sub_log {r m : ℝ} (hr : 0 ≤ r) (hrm : r ≤ m) :
    Real.log (1 + 1 / ((m + 2) ^ (2 : ℕ))) ≤
      Real.log ((r + 2) / (r + 1)) - Real.log ((r + 3) / (r + 2)) := by
  have hr1 : 0 < r + 1 := by linarith
  have hr2 : 0 < r + 2 := by linarith
  have hr3 : 0 < r + 3 := by linarith
  rw [← Real.log_div (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have hquot :
      ((r + 2) / (r + 1)) / ((r + 3) / (r + 2)) =
        1 + 1 / ((r + 1) * (r + 3)) := by
    field_simp
    ring
  rw [hquot]
  have hprod_le : (r + 1) * (r + 3) ≤ (m + 2) ^ (2 : ℕ) := by
    nlinarith
  have hinv : 1 / ((m + 2) ^ (2 : ℕ)) ≤ 1 / ((r + 1) * (r + 3)) :=
    one_div_le_one_div_of_le (by positivity) hprod_le
  linarith

/-- **Quantitative Concavity Lower Bound on Per-Prime Deficit (Nicolas 1971):**
Whenever `k` differs from `optExp ε p` by at least `2` (`k + 2 ≤ optExp ε p` or
`optExp ε p + 2 ≤ k`), the local deficit `localGain ε p (optExp ε p) - localGain ε p k` is at
least `Real.log (1 + 1 / (optExp ε p + 2) ^ 2)`. -/
theorem localGain_optExp_sub_ge_of_dist_ge_two {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp2 : 2 ≤ p)
    {k : ℕ} (hk : k + 2 ≤ optExp ε p ∨ optExp ε p + 2 ≤ k) :
    Real.log (1 + 1 / (((optExp ε p : ℝ) + 2) ^ (2 : ℕ))) ≤
      localGain ε p (optExp ε p) - localGain ε p k := by
  set m : ℕ := optExp ε p
  rcases hk with hlow | hhigh
  · set r : ℕ := m - 2
    have hm_eq : m = r + 2 := by omega
    have hkr : k ≤ r := by omega
    have hle_r : localGain ε p k ≤ localGain ε p r :=
      localGain_le_of_le_optExp hε hp2 hkr (by omega)
    have hstep_top : 0 ≤ localGain ε p (r + 2) - localGain ε p (r + 1) :=
      localGain_succ_sub_nonneg hε hp2 (k := r + 1) (by omega)
    have hdiff1 := localGain_succ_sub ε p (r + 1)
    have hdiff0 := localGain_succ_sub ε p r
    have hr2_eq : localGain ε p ((r + 1) + 1) = localGain ε p m := by
      congr 1
      omega
    have hr1_cast : ((r + 1 : ℕ) : ℝ) + 2 = (r : ℝ) + 3 := by push_cast; ring
    have hr0_cast : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by push_cast; ring
    rw [hr2_eq, hr1_cast, hr0_cast] at hdiff1
    rw [show r + 2 = m by omega] at hstep_top
    have hlog_bound :=
      log_one_add_inv_sq_le_log_sub_log (r := (r : ℝ)) (m := (m : ℝ))
        (by positivity) (by exact_mod_cast (show r ≤ m by omega))
    linarith
  · have hle_m2 : localGain ε p k ≤ localGain ε p (m + 2) := by
      rcases eq_or_lt_of_le hhigh with rfl | hlt
      · exact le_rfl
      · exact (localGain_lt_of_optExp_le hε hp2 (by omega) hlt).le
    have hstep0 : localGain ε p (m + 1) - localGain ε p m < 0 :=
      localGain_succ_sub_neg hε hp2 (le_refl m)
    have hdiff0 := localGain_succ_sub ε p m
    have hdiff1 := localGain_succ_sub ε p (m + 1)
    have hm1_cast : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
    have hm0_cast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hm1_cast, hm0_cast, show (m + 1) + 1 = m + 2 by omega] at hdiff1
    have hlog_bound :=
      log_one_add_inv_sq_le_log_sub_log (r := (m : ℝ)) (m := (m : ℝ))
        (by positivity) (le_refl _)
    linarith

end Erdos381
