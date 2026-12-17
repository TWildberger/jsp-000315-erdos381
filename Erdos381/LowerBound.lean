module

public import Erdos381.Basic
public import Erdos381.AnalyticTools

/-!
# Erdős (1944) Direct Dual Prime-Swap & Lower Bound `Q(x) ≥ (log x)^(1 + c)`

This module formalizes Erdős's (1944) theorem (*On highly composite numbers*, J. London Math. Soc.
**19**, 130–133) reducing both the pointwise short-gap successor theorem for highly composite
numbers and the counting lower bound `Q(x) ≥ (log x)^(1 + c)` to the minimal 1-prime
short-interval hypothesis `ShortIntervalPrimeHypothesis` (`∃ τ₀ ∈ (0, 1), ∀ᶠ y, ∃ p ∈ (y, y + y^τ₀]`):

1. **Minimal Short-Interval Prime Interface & Disjoint-Block Prime Clusters:**
   `ShortIntervalPrimeHypothesis`, the general constant-width disjoint-block cluster builder
   `exists_finset_primes_Ioc_of_shortInterval` (reusable in Nicolas's upper bound), and the
   symmetric upward/downward corollaries `exists_finset_primes_above_of_shortInterval` and
   `exists_finset_primes_below_of_shortInterval`.
2. **Strict Dual-Swap Divisor Gain (`dual_swap_strict_divisor_gain`):**
   Because `3 ^ s ≠ 2 ^ (t + s)` for `s ≥ 1`, at least one of Erdős's two complementary prime-swap
   perturbations `m₁ = (n / ∏ q ∈ A, q) * ∏ P ∈ B, P` and `m₂ = (n / ∏ p ∈ C, p) * ∏ Q ∈ D, Q`
   strictly increases the divisor count `σ 0 n`.
3. **Pointwise HCN Short-Gap Theorem (`erdos_pointwise_next_hcn_gap_of_shortInterval`):**
   Balancing Dirichlet approximation of `δ = log q / log P` at denominator bound `⌊P^α⌋₊`
   (`α = (1 - τ₀) / 6`) against short-interval prime clusters around `P = n.maxPrimeFac` and the
   largest squared prime factor `q` of `n` yields a highly composite `n₁ ∈ (n, n(1 + (log n)^(-c))]`.
4. **Erdős (1944) Main Counting Lower Bound (`erdos_1944_lower_bound_of_shortInterval`):**
   Iterating the pointwise successor bound across `(√x, x]` produces at least `(log x)^(1 + c)`
   distinct highly composite numbers `≤ x` for all sufficiently large `x`.
-/

@[expose] public section

open Filter
open scoped ArithmeticFunction.sigma BigOperators

namespace Erdos381

/-! ### 1. Minimal Short-Interval Prime Interface & Disjoint-Block Prime Clusters -/

/-- **Minimal 1-Prime Short-Interval Hypothesis** (discharged unconditionally in `Hoheisel.lean`):
there exists an exponent `τ₀ ∈ (0, 1)` such that for all sufficiently large `y : ℝ`, the interval
`(y, y + y ^ τ₀]` contains at least one prime number. -/
def ShortIntervalPrimeHypothesis : Prop :=
  ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ᶠ y : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y + y ^ τ₀

/-- **Reusable Disjoint-Block Short-Interval Prime Cluster Lemma**:
partitioning `(a, a + h * w]` into `h` disjoint subintervals `(a + j * w, a + (j + 1) * w]` of
width `w ≥ (a + h * w) ^ τ₀` (`a ≥ Y₀`, `a ≥ 0`, `τ₀ > 0`) guarantees at least one prime in each
block, producing a `Finset ℕ` of `h` distinct primes in `(a, a + h * w]`. -/
theorem exists_finset_primes_Ioc_of_shortInterval
    {τ₀ Y₀ : ℝ} (hτ₀_pos : 0 < τ₀)
    (hshort : ∀ y : ℝ, Y₀ ≤ y → ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y + y ^ τ₀)
    {a w : ℝ} (ha0 : 0 ≤ a) (haY : Y₀ ≤ a) (hw0 : 0 ≤ w)
    (h : ℕ) (hw : (a + (h : ℝ) * w) ^ τ₀ ≤ w) :
    ∃ S : Finset ℕ, S.card = h ∧
      ∀ p ∈ S, p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ a + (h : ℝ) * w := by
  induction h with
  | zero =>
    exact ⟨∅, by simp, by simp⟩
  | succ h ih =>
    have hy0 : 0 ≤ a + (h : ℝ) * w := by positivity
    have hy_le : a + (h : ℝ) * w ≤ a + ((h + 1 : ℕ) : ℝ) * w := by
      push_cast
      linarith
    have hy_pow : (a + (h : ℝ) * w) ^ τ₀ ≤ w :=
      (Real.rpow_le_rpow hy0 hy_le hτ₀_pos.le).trans hw
    obtain ⟨S, hScard, hS⟩ := ih hy_pow
    have hyY : Y₀ ≤ a + (h : ℝ) * w := by
      have : 0 ≤ (h : ℝ) * w := by positivity
      linarith
    obtain ⟨p₀, hp₀_prime, hp₀_gt, hp₀_le⟩ := hshort (a + (h : ℝ) * w) hyY
    have hp₀_notMem : p₀ ∉ S := by
      intro hm
      linarith [(hS p₀ hm).2.2]
    refine ⟨insert p₀ S, by rw [Finset.card_insert_of_notMem hp₀_notMem, hScard], ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · refine ⟨hp₀_prime, ?_, ?_⟩
      · have : 0 ≤ (h : ℝ) * w := by positivity
        linarith
      · have htop : a + (h : ℝ) * w + w = a + ((h + 1 : ℕ) : ℝ) * w := by
          push_cast
          ring
        linarith
    · obtain ⟨hpp, hgt, hle⟩ := hS p hpS
      exact ⟨hpp, hgt, hle.trans hy_le⟩

/-- **Upward Short-Interval Prime Cluster Lemma**:
whenever `0 ≤ y`, `Y₀ ≤ y`, and `2 * h * y ^ τ₀ ≤ y / 2`, the interval
`(y, y + 2 * h * y ^ τ₀]` contains at least `h` distinct primes. -/
theorem exists_finset_primes_above_of_shortInterval
    {τ₀ Y₀ : ℝ} (hτ₀_pos : 0 < τ₀) (hτ₀_lt : τ₀ < 1)
    (hshort : ∀ y : ℝ, Y₀ ≤ y → ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y + y ^ τ₀)
    {y : ℝ} (hy0 : 0 ≤ y) (hyY : Y₀ ≤ y) (h : ℕ)
    (hhy : 2 * (h : ℝ) * y ^ τ₀ ≤ y / 2) :
    ∃ S : Finset ℕ, S.card = h ∧
      ∀ p ∈ S, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y + 2 * (h : ℝ) * y ^ τ₀ := by
  have hyτ_nn : 0 ≤ y ^ τ₀ := Real.rpow_nonneg hy0 τ₀
  have hw0 : 0 ≤ 2 * y ^ τ₀ := by positivity
  have hsum_le : y + (h : ℝ) * (2 * y ^ τ₀) ≤ 2 * y := by linarith
  have hsum_nn : 0 ≤ y + (h : ℝ) * (2 * y ^ τ₀) := by positivity
  have h2τ : (2 : ℝ) ^ τ₀ ≤ 2 := by
    calc (2 : ℝ) ^ τ₀ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hτ₀_lt.le
      _ = 2 := Real.rpow_one 2
  have hw : (y + (h : ℝ) * (2 * y ^ τ₀)) ^ τ₀ ≤ 2 * y ^ τ₀ := by
    calc (y + (h : ℝ) * (2 * y ^ τ₀)) ^ τ₀
        ≤ (2 * y) ^ τ₀ := Real.rpow_le_rpow hsum_nn hsum_le hτ₀_pos.le
      _ = (2 : ℝ) ^ τ₀ * y ^ τ₀ := Real.mul_rpow (by norm_num) hy0
      _ ≤ 2 * y ^ τ₀ := mul_le_mul_of_nonneg_right h2τ hyτ_nn
  obtain ⟨S, hScard, hS⟩ :=
    exists_finset_primes_Ioc_of_shortInterval hτ₀_pos hshort hy0 hyY hw0 h hw
  refine ⟨S, hScard, fun p hp => ?_⟩
  obtain ⟨hpp, hgt, hle⟩ := hS p hp
  exact ⟨hpp, hgt, by linarith⟩

/-- **Downward Short-Interval Prime Cluster Lemma**:
whenever `0 ≤ y`, `Y₀ ≤ y / 2`, and `2 * h * y ^ τ₀ ≤ y / 2`, the interval
`(y - 2 * h * y ^ τ₀, y]` contains at least `h` distinct primes. -/
theorem exists_finset_primes_below_of_shortInterval
    {τ₀ Y₀ : ℝ} (hτ₀_pos : 0 < τ₀)
    (hshort : ∀ y : ℝ, Y₀ ≤ y → ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y + y ^ τ₀)
    {y : ℝ} (hy0 : 0 ≤ y) (hyY : Y₀ ≤ y / 2) (h : ℕ)
    (hhy : 2 * (h : ℝ) * y ^ τ₀ ≤ y / 2) :
    ∃ S : Finset ℕ, S.card = h ∧
      ∀ p ∈ S, p.Prime ∧ y - 2 * (h : ℝ) * y ^ τ₀ < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  let a : ℝ := y - 2 * (h : ℝ) * y ^ τ₀
  let w : ℝ := 2 * y ^ τ₀
  have hyτ_nn : 0 ≤ y ^ τ₀ := Real.rpow_nonneg hy0 τ₀
  have ha_ge : y / 2 ≤ a := by dsimp [a]; linarith
  have ha0 : 0 ≤ a := by linarith
  have haY : Y₀ ≤ a := hyY.trans ha_ge
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have haw : a + (h : ℝ) * w = y := by dsimp [a, w]; ring
  have hw : (a + (h : ℝ) * w) ^ τ₀ ≤ w := by
    rw [haw]
    dsimp [w]
    linarith
  obtain ⟨S, hScard, hS⟩ :=
    exists_finset_primes_Ioc_of_shortInterval hτ₀_pos hshort ha0 haY hw0 h hw
  refine ⟨S, hScard, fun p hp => ?_⟩
  obtain ⟨hpp, hgt, hle⟩ := hS p hp
  rw [haw] at hle
  exact ⟨hpp, hgt, hle⟩

/-! ### 2. Strict Dual-Swap Divisor Gain -/

/-- No positive power of `3` equals any power of `2` (`3 ^ s ≠ 2 ^ k` for `1 ≤ s`). -/
theorem three_pow_ne_two_pow {s k : ℕ} (hs : 1 ≤ s) : 3 ^ s ≠ 2 ^ k := by
  intro heq
  have hdvd3 : 3 ∣ 3 ^ s := dvd_pow_self 3 (by omega)
  rw [heq] at hdvd3
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd3
  omega

/-- Arithmetic strictness of Erdős's dual divisor-multiplier comparison (`3 ^ s` vs `2 ^ (t + s)`). -/
theorem mul_three_pow_lt_or_gt_mul_two_pow {d s t : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    d * 3 ^ s < d * 2 ^ (t + s) ∨ d * 2 ^ (t + s) < d * 3 ^ s := by
  rcases lt_or_gt_of_ne (three_pow_ne_two_pow hs (k := t + s)) with hlt | hgt
  · exact Or.inl (Nat.mul_lt_mul_of_pos_left hlt hd)
  · exact Or.inr (Nat.mul_lt_mul_of_pos_left hgt hd)

/-- **Erdős (1944) Strict Dual-Swap Divisor Gain**:
Given `n ≥ 1`, `1 ≤ s`, and prime sets `A, B, C, D` with `|A| = |D| = s`, `|B| = |C| = t`,
`Disjoint C D`, `2 ≤ n.factorization q` on `A`, `¬ P ∣ n` on `B`, and `n.factorization = 1` on
`C` and `D`, the two perturbations
`m₁ = (n / ∏ q ∈ A, q) * ∏ P ∈ B, P` and `m₂ = (n / ∏ p ∈ C, p) * ∏ Q ∈ D, Q`
satisfy `σ 0 n < σ 0 m₁ ∨ σ 0 n < σ 0 m₂`. -/
theorem dual_swap_strict_divisor_gain
    {n s t : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    {A B C D : Finset ℕ}
    (hA_card : A.card = s) (hB_card : B.card = t)
    (hC_card : C.card = t) (hD_card : D.card = s)
    (hA_prime : ∀ q ∈ A, q.Prime) (hA_fac : ∀ q ∈ A, 2 ≤ n.factorization q)
    (hB_prime : ∀ P ∈ B, P.Prime) (hB_ndvd : ∀ P ∈ B, ¬ P ∣ n)
    (hC_prime : ∀ p ∈ C, p.Prime) (hC_fac : ∀ p ∈ C, n.factorization p = 1)
    (hD_prime : ∀ Q ∈ D, Q.Prime) (hD_fac : ∀ Q ∈ D, n.factorization Q = 1)
    (hCD : Disjoint C D) :
    σ 0 n < σ 0 ((n / ∏ q ∈ A, q) * ∏ P ∈ B, P) ∨
      σ 0 n < σ 0 ((n / ∏ p ∈ C, p) * ∏ Q ∈ D, Q) := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hσn_pos : 0 < σ 0 n := sigma_zero_pos hn
  -- Step 1: Lower bound `2 ^ (t + s) * σ 0 n ≤ 3 ^ s * σ 0 m₁`
  have hA_dvd : ∀ q ∈ A, q ∣ n := fun q hq =>
    ((hA_prime q hq).dvd_iff_one_le_factorization hn0).mpr (by linarith [hA_fac q hq])
  have hPA_dvd : (∏ q ∈ A, q) ∣ n := prod_primes_dvd_of_forall_dvd hA_prime hA_dvd
  have hPA_pos : 0 < ∏ q ∈ A, q := Finset.prod_pos fun q hq => (hA_prime q hq).pos
  have hdivA_pos : 0 < n / ∏ q ∈ A, q := Nat.div_pos (Nat.le_of_dvd hn hPA_dvd) hPA_pos
  have hB_ndvd_div : ∀ P ∈ B, ¬ P ∣ (n / ∏ q ∈ A, q) := by
    intro P hP hdvd_div
    apply hB_ndvd P hP
    exact dvd_of_mul_right_dvd
      ((Nat.div_mul_cancel hPA_dvd) ▸ mul_dvd_mul_right hdvd_div (∏ q ∈ A, q))
  set m₁ := (n / ∏ q ∈ A, q) * ∏ P ∈ B, P
  have hσ_m₁_mul : σ 0 m₁ = 2 ^ t * σ 0 (n / ∏ q ∈ A, q) := by
    have h := sigma_zero_mul_prod_primes_of_forall_not_dvd hdivA_pos.ne' hB_prime hB_ndvd_div
    rwa [hB_card] at h
  have hσ_divA := prod_mul_sigma_zero_div_prod_primes hn0 hA_prime hA_dvd
  have hA_ratio :
      2 ^ s * ∏ q ∈ A, (n.factorization q + 1) ≤ 3 ^ s * ∏ q ∈ A, n.factorization q := by
    calc 2 ^ s * ∏ q ∈ A, (n.factorization q + 1)
        = (∏ _q ∈ A, 2) * ∏ q ∈ A, (n.factorization q + 1) := by
            rw [Finset.prod_const, hA_card]
      _ = ∏ q ∈ A, (2 * (n.factorization q + 1)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ q ∈ A, (3 * n.factorization q) := by
            refine Finset.prod_le_prod fun q hq => ?_
            have := hA_fac q hq
            omega
      _ = (∏ _q ∈ A, 3) * ∏ q ∈ A, n.factorization q := Finset.prod_mul_distrib
      _ = 3 ^ s * ∏ q ∈ A, n.factorization q := by
            rw [Finset.prod_const, hA_card]
  have hprodA_pos : 0 < ∏ q ∈ A, (n.factorization q + 1) :=
    Finset.prod_pos fun _ _ => Nat.succ_pos _
  have hm₁_ineq_mul :
      (∏ q ∈ A, (n.factorization q + 1)) * (2 ^ (t + s) * σ 0 n) ≤
        (∏ q ∈ A, (n.factorization q + 1)) * (3 ^ s * σ 0 m₁) := by
    calc (∏ q ∈ A, (n.factorization q + 1)) * (2 ^ (t + s) * σ 0 n)
        = 2 ^ t * (2 ^ s * ∏ q ∈ A, (n.factorization q + 1)) * σ 0 n := by
            rw [pow_add]
            ring
      _ ≤ 2 ^ t * (3 ^ s * ∏ q ∈ A, n.factorization q) * σ 0 n := by
            exact Nat.mul_le_mul_right (σ 0 n) (Nat.mul_le_mul_left (2 ^ t) hA_ratio)
      _ = 3 ^ s * 2 ^ t * ((∏ q ∈ A, n.factorization q) * σ 0 n) := by ring
      _ = 3 ^ s * 2 ^ t * ((∏ q ∈ A, (n.factorization q + 1)) * σ 0 (n / ∏ q ∈ A, q)) := by
            rw [← hσ_divA]
      _ = (∏ q ∈ A, (n.factorization q + 1)) * (3 ^ s * (2 ^ t * σ 0 (n / ∏ q ∈ A, q))) := by
            ring
      _ = (∏ q ∈ A, (n.factorization q + 1)) * (3 ^ s * σ 0 m₁) := by
            rw [← hσ_m₁_mul]
  have hm₁_ineq : 2 ^ (t + s) * σ 0 n ≤ 3 ^ s * σ 0 m₁ :=
    Nat.le_of_mul_le_mul_left hm₁_ineq_mul hprodA_pos
  -- Step 2: Exact identity `2 ^ (t + s) * σ 0 m₂ = 3 ^ s * σ 0 n`
  have hC_dvd : ∀ p ∈ C, p ∣ n := fun p hp =>
    ((hC_prime p hp).dvd_iff_one_le_factorization hn0).mpr (by rw [hC_fac p hp])
  have hPC_dvd : (∏ p ∈ C, p) ∣ n := prod_primes_dvd_of_forall_dvd hC_prime hC_dvd
  have hPC_pos : 0 < ∏ p ∈ C, p := Finset.prod_pos fun p hp => (hC_prime p hp).pos
  have hdivC_pos : 0 < n / ∏ p ∈ C, p := Nat.div_pos (Nat.le_of_dvd hn hPC_dvd) hPC_pos
  have hD_fac_div : ∀ Q ∈ D, (n / ∏ p ∈ C, p).factorization Q = 1 := by
    intro Q hQ
    have hQ_notMem_C : Q ∉ C := Finset.disjoint_right.mp hCD hQ
    rw [Nat.factorization_div hPC_dvd, Finsupp.tsub_apply,
      factorization_prod_primes_eq_zero_of_notMem hC_prime hQ_notMem_C, Nat.sub_zero]
    exact hD_fac Q hQ
  set m₂ := (n / ∏ p ∈ C, p) * ∏ Q ∈ D, Q
  have hσ_m₂_mul :=
    two_pow_mul_sigma_zero_mul_prod_primes_of_forall_eq_one hdivC_pos.ne' hD_prime hD_fac_div
  rw [hD_card] at hσ_m₂_mul
  have hσ_divC := two_pow_mul_sigma_zero_div_prod_primes_of_forall_eq_one hn0 hC_prime hC_fac
  rw [hC_card] at hσ_divC
  have hm₂_eq : 2 ^ (t + s) * σ 0 m₂ = 3 ^ s * σ 0 n := by
    calc 2 ^ (t + s) * σ 0 m₂
        = 2 ^ t * (2 ^ s * σ 0 m₂) := by rw [pow_add]; ring
      _ = 2 ^ t * (3 ^ s * σ 0 (n / ∏ p ∈ C, p)) := by rw [hσ_m₂_mul]
      _ = 3 ^ s * (2 ^ t * σ 0 (n / ∏ p ∈ C, p)) := by ring
      _ = 3 ^ s * σ 0 n := by rw [hσ_divC]
  -- Step 3: Dichotomy `3 ^ s < 2 ^ (t + s)` vs `2 ^ (t + s) < 3 ^ s`
  rcases lt_or_gt_of_ne (three_pow_ne_two_pow hs (k := t + s)) with hlt | hgt
  · left
    have hlt_mul : 3 ^ s * σ 0 n < 3 ^ s * σ 0 m₁ :=
      (Nat.mul_lt_mul_of_pos_right hlt hσn_pos).trans_le hm₁_ineq
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  · right
    have hgt_mul : 2 ^ (t + s) * σ 0 n < 2 ^ (t + s) * σ 0 m₂ := by
      rw [hm₂_eq]
      exact Nat.mul_lt_mul_of_pos_right hgt hσn_pos
    exact Nat.lt_of_mul_lt_mul_left hgt_mul

/-! ### 3. Pointwise Highly Composite Short-Gap Theorem -/

private theorem exp_le_one_add_two_mul {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    Real.exp z ≤ 1 + 2 * z := by
  have h1 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have hexp_pos : 0 < Real.exp z := Real.exp_pos z
  have hmul : (1 - z) * Real.exp z ≤ 1 := by
    calc (1 - z) * Real.exp z
        ≤ Real.exp (-z) * Real.exp z := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = Real.exp (-z + z) := (Real.exp_add (-z) z).symm
      _ = 1 := by simp
  have hquad : 1 ≤ (1 - z) * (1 + 2 * z) := by nlinarith
  have h1z_pos : 0 < 1 - z := by linarith
  exact le_of_mul_le_mul_left (hmul.trans hquad) h1z_pos

private theorem rpow_neg_anti {a b γ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hγ : 0 ≤ γ) :
    b ^ (-γ) ≤ a ^ (-γ) := by
  rw [Real.rpow_neg (ha.le.trans hab), Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha γ) (Real.rpow_le_rpow ha.le hab hγ)

private theorem mul_one_add_two_mul_rpow_neg_sub {X u τ₀ : ℝ} (hX : 0 < X) :
    X * (1 + 2 * u * X ^ (-(1 - τ₀))) = X + 2 * u * X ^ τ₀ := by
  have h1 : X * X ^ (-(1 - τ₀)) = X ^ τ₀ := by
    calc X * X ^ (-(1 - τ₀))
        = X ^ (1 : ℝ) * X ^ (-(1 - τ₀)) := by rw [Real.rpow_one]
      _ = X ^ (1 + -(1 - τ₀)) := (Real.rpow_add hX _ _).symm
      _ = X ^ τ₀ := by congr 1; ring
  calc X * (1 + 2 * u * X ^ (-(1 - τ₀)))
      = X + 2 * u * (X * X ^ (-(1 - τ₀))) := by ring
    _ = X + 2 * u * X ^ τ₀ := by rw [h1]

private theorem mul_one_sub_two_mul_rpow_neg_sub {X u τ₀ : ℝ} (hX : 0 < X) :
    X * (1 - 2 * u * X ^ (-(1 - τ₀))) = X - 2 * u * X ^ τ₀ := by
  have h1 : X * X ^ (-(1 - τ₀)) = X ^ τ₀ := by
    calc X * X ^ (-(1 - τ₀))
        = X ^ (1 : ℝ) * X ^ (-(1 - τ₀)) := by rw [Real.rpow_one]
      _ = X ^ (1 + -(1 - τ₀)) := (Real.rpow_add hX _ _).symm
      _ = X ^ τ₀ := by congr 1; ring
  calc X * (1 - 2 * u * X ^ (-(1 - τ₀)))
      = X - 2 * u * (X * X ^ (-(1 - τ₀))) := by ring
    _ = X - 2 * u * X ^ τ₀ := by rw [h1]

private theorem log_prod_div_prod_le
    {U V : Finset ℕ} {X Y δU δV : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hδU : 0 ≤ δU) (hδV0 : 0 ≤ δV) (hδV1 : δV ≤ 1 / 2)
    (hU_pos : ∀ p ∈ U, (0 : ℝ) < (p : ℝ))
    (hU_le : ∀ p ∈ U, (p : ℝ) ≤ X * (1 + δU))
    (hV_ge : ∀ r ∈ V, Y * (1 - δV) ≤ (r : ℝ)) :
    Real.log ((∏ p ∈ U, (p : ℝ)) / (∏ r ∈ V, (r : ℝ))) ≤
      (U.card : ℝ) * Real.log X - (V.card : ℝ) * Real.log Y +
        (U.card : ℝ) * δU + 2 * (V.card : ℝ) * δV := by
  have h1δU_pos : 0 < 1 + δU := by linarith
  have h1δV_pos : 0 < 1 - δV := by linarith
  have hX1_pos : 0 < X * (1 + δU) := mul_pos hX h1δU_pos
  have hY1_pos : 0 < Y * (1 - δV) := mul_pos hY h1δV_pos
  have hprodU_pos : 0 < ∏ p ∈ U, (p : ℝ) := Finset.prod_pos hU_pos
  have hprodV_pos : 0 < ∏ r ∈ V, (r : ℝ) :=
    Finset.prod_pos fun r hr => hY1_pos.trans_le (hV_ge r hr)
  have hprodU_le : ∏ p ∈ U, (p : ℝ) ≤ (X * (1 + δU)) ^ U.card := by
    calc ∏ p ∈ U, (p : ℝ)
        ≤ ∏ _p ∈ U, (X * (1 + δU)) :=
          Finset.prod_le_prod₀ (fun p hp => (hU_pos p hp).le) hU_le
      _ = (X * (1 + δU)) ^ U.card := Finset.prod_const _
  have hprodV_ge : (Y * (1 - δV)) ^ V.card ≤ ∏ r ∈ V, (r : ℝ) := by
    calc (Y * (1 - δV)) ^ V.card
        = ∏ _r ∈ V, (Y * (1 - δV)) := (Finset.prod_const _).symm
      _ ≤ ∏ r ∈ V, (r : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => hY1_pos.le) hV_ge
  have hquot_le :
      (∏ p ∈ U, (p : ℝ)) / (∏ r ∈ V, (r : ℝ)) ≤
        (X * (1 + δU)) ^ U.card / (Y * (1 - δV)) ^ V.card := by
    calc (∏ p ∈ U, (p : ℝ)) / (∏ r ∈ V, (r : ℝ))
        ≤ (X * (1 + δU)) ^ U.card / (∏ r ∈ V, (r : ℝ)) :=
          div_le_div_of_nonneg_right hprodU_le hprodV_pos.le
      _ ≤ (X * (1 + δU)) ^ U.card / (Y * (1 - δV)) ^ V.card :=
          div_le_div_of_nonneg_left (pow_nonneg hX1_pos.le _) (pow_pos hY1_pos _) hprodV_ge
  have hlog_quot :
      Real.log ((∏ p ∈ U, (p : ℝ)) / (∏ r ∈ V, (r : ℝ))) ≤
        Real.log ((X * (1 + δU)) ^ U.card / (Y * (1 - δV)) ^ V.card) :=
    Real.log_le_log (div_pos hprodU_pos hprodV_pos) hquot_le
  have hlog_expand :
      Real.log ((X * (1 + δU)) ^ U.card / (Y * (1 - δV)) ^ V.card) =
        (U.card : ℝ) * Real.log X + (U.card : ℝ) * Real.log (1 + δU) -
          (V.card : ℝ) * Real.log Y - (V.card : ℝ) * Real.log (1 - δV) := by
    rw [Real.log_div (pow_ne_zero _ hX1_pos.ne') (pow_ne_zero _ hY1_pos.ne'),
      Real.log_pow, Real.log_pow, Real.log_mul hX.ne' h1δU_pos.ne',
      Real.log_mul hY.ne' h1δV_pos.ne']
    ring
  have hlog_δU : Real.log (1 + δU) ≤ δU := by
    linarith [Real.log_le_sub_one_of_pos h1δU_pos]
  have hlog_δV : -Real.log (1 - δV) ≤ 2 * δV := by
    rw [← Real.log_inv]
    have h1 : Real.log (1 - δV)⁻¹ ≤ (1 - δV)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1δV_pos)
    have h2 : (1 - δV)⁻¹ - 1 ≤ 2 * δV := by
      rw [inv_eq_one_div, div_sub_one h1δV_pos.ne', div_le_iff₀ h1δV_pos]
      nlinarith
    linarith
  have hU_nn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  have hV_nn : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem perturbation_le_mul_exp_of_shortInterval
    {n : ℕ} (hn : 1 ≤ n)
    {U V : Finset ℕ} (hV_prime : ∀ r ∈ V, r.Prime) (hV_dvd : ∀ r ∈ V, r ∣ n)
    (hU_prime : ∀ p ∈ U, p.Prime)
    {X Y δU δV z : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hδU : 0 ≤ δU) (hδV0 : 0 ≤ δV) (hδV1 : δV ≤ 1 / 2)
    (hU_le : ∀ p ∈ U, (p : ℝ) ≤ X * (1 + δU))
    (hV_ge : ∀ r ∈ V, Y * (1 - δV) ≤ (r : ℝ))
    (hz : (U.card : ℝ) * Real.log X - (V.card : ℝ) * Real.log Y +
      (U.card : ℝ) * δU + 2 * (V.card : ℝ) * δV ≤ z) :
    (((n / ∏ r ∈ V, r) * ∏ p ∈ U, p : ℕ) : ℝ) ≤ (n : ℝ) * Real.exp z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPV_dvd : (∏ r ∈ V, r) ∣ n := prod_primes_dvd_of_forall_dvd hV_prime hV_dvd
  have hPV_pos : 0 < ∏ r ∈ V, r := Finset.prod_pos fun r hr => (hV_prime r hr).pos
  have hPU_pos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp => (hU_prime p hp).pos
  have hdiv_pos : 0 < n / ∏ r ∈ V, r := Nat.div_pos (Nat.le_of_dvd hn hPV_dvd) hPV_pos
  set m : ℕ := (n / ∏ r ∈ V, r) * ∏ p ∈ U, p
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (mul_pos hdiv_pos hPU_pos)
  have hm_ratio : (m : ℝ) / (n : ℝ) = (∏ p ∈ U, (p : ℝ)) / (∏ r ∈ V, (r : ℝ)) := by
    have hmul_nat : m * ∏ r ∈ V, r = n * ∏ p ∈ U, p := by
      calc ((n / ∏ r ∈ V, r) * ∏ p ∈ U, p) * ∏ r ∈ V, r
          = ((n / ∏ r ∈ V, r) * ∏ r ∈ V, r) * ∏ p ∈ U, p := by ring
        _ = n * ∏ p ∈ U, p := by rw [Nat.div_mul_cancel hPV_dvd]
    have hmul_real : (m : ℝ) * (∏ r ∈ V, (r : ℝ)) = (n : ℝ) * (∏ p ∈ U, (p : ℝ)) := by
      have hcast : ((m * ∏ r ∈ V, r : ℕ) : ℝ) = ((n * ∏ p ∈ U, p : ℕ) : ℝ) :=
        congrArg Nat.cast hmul_nat
      simpa [Nat.cast_mul, Nat.cast_prod] using hcast
    have hPV_ne : (∏ r ∈ V, (r : ℝ)) ≠ 0 := by
      rw [← Nat.cast_prod]
      exact Nat.cast_ne_zero.mpr hPV_pos.ne'
    rw [div_eq_div_iff hn_pos.ne' hPV_ne, hmul_real, mul_comm]
  have hlog_m : Real.log ((m : ℝ) / (n : ℝ)) ≤ z := by
    rw [hm_ratio]
    exact (log_prod_div_prod_le hX hY hδU hδV0 hδV1
      (fun p hp => Nat.cast_pos.mpr (hU_prime p hp).pos) hU_le hV_ge).trans hz
  have hquot : (m : ℝ) / (n : ℝ) ≤ Real.exp z := by
    rw [← Real.exp_log (div_pos hm_pos hn_pos)]
    exact Real.exp_le_exp.mpr hlog_m
  rw [div_le_iff₀ hn_pos] at hquot
  calc (m : ℝ) ≤ Real.exp z * (n : ℝ) := hquot
    _ = (n : ℝ) * Real.exp z := mul_comm _ _

private theorem exp_eight_mul_rpow_neg_mul_log_le
    {α P_real L : ℝ} (hα : 0 < α) (hP : 1 ≤ P_real)
    (hPL : (1 / 24 : ℝ) * L ≤ P_real)
    (hL : (max ((64 / α) * (24 : ℝ) ^ (3 * α / 4)) 2) ^ (4 / α) ≤ L) :
    Real.exp (8 * P_real ^ (-α) * Real.log P_real) ≤ 1 + L ^ (-(α / 2)) := by
  have hP_pos : 0 < P_real := zero_lt_one.trans_le hP
  have hL_ge1 : 1 ≤ L := by
    have h1 : (2 : ℝ) ^ (4 / α) ≤
        (max ((64 / α) * (24 : ℝ) ^ (3 * α / 4)) 2) ^ (4 / α) :=
      Real.rpow_le_rpow (by norm_num) (le_max_right _ _) (by positivity)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 / α) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    exact (h2.trans h1).trans hL
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  have hlogP_nn : 0 ≤ Real.log P_real := Real.log_nonneg hP
  set z : ℝ := 8 * P_real ^ (-α) * Real.log P_real
  have hz_nn : 0 ≤ z := by dsimp [z]; positivity
  have hlogP_rpow : Real.log P_real ≤ (4 / α) * P_real ^ (α / 4) := by
    have h := Real.log_le_rpow_div hP_pos.le (ε := α / 4) (by positivity)
    have heq : P_real ^ (α / 4) / (α / 4) = (4 / α) * P_real ^ (α / 4) := by
      field_simp [hα.ne']
    rwa [heq] at h
  have h2z_P : 2 * z ≤ (64 / α) * P_real ^ (-(3 * α / 4)) := by
    dsimp [z]
    calc 2 * (8 * P_real ^ (-α) * Real.log P_real)
        = (16 * P_real ^ (-α)) * Real.log P_real := by ring
      _ ≤ (16 * P_real ^ (-α)) * ((4 / α) * P_real ^ (α / 4)) :=
          mul_le_mul_of_nonneg_left hlogP_rpow (by positivity)
      _ = (64 / α) * (P_real ^ (-α) * P_real ^ (α / 4)) := by ring
      _ = (64 / α) * P_real ^ (-α + α / 4) := by rw [← Real.rpow_add hP_pos]
      _ = (64 / α) * P_real ^ (-(3 * α / 4)) := by congr 2; ring
  have hP_to_L :
      P_real ^ (-(3 * α / 4)) ≤ (24 : ℝ) ^ (3 * α / 4) * L ^ (-(3 * α / 4)) := by
    have h1 : P_real ^ (-(3 * α / 4)) ≤ ((1 / 24 : ℝ) * L) ^ (-(3 * α / 4)) :=
      rpow_neg_anti (by positivity) hPL (by positivity)
    have h2 : ((1 / 24 : ℝ) * L) ^ (-(3 * α / 4)) =
        (24 : ℝ) ^ (3 * α / 4) * L ^ (-(3 * α / 4)) := by
      rw [Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hL_pos.le, mul_inv,
        ← Real.rpow_neg hL_pos.le]
      congr 1
      rw [one_div, Real.inv_rpow (by norm_num), inv_inv]
    exact h1.trans_eq h2
  set K_const : ℝ := (64 / α) * (24 : ℝ) ^ (3 * α / 4)
  have hK_nn : 0 ≤ max K_const 2 := le_trans (by norm_num) (le_max_right K_const 2)
  have hL_α4_ge : max K_const 2 ≤ L ^ (α / 4) := by
    calc max K_const 2
        = (max K_const 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (max K_const 2) ^ ((4 / α) * (α / 4)) := by
          congr 1
          field_simp [hα.ne']
      _ = ((max K_const 2) ^ (4 / α)) ^ (α / 4) := Real.rpow_mul hK_nn _ _
      _ ≤ L ^ (α / 4) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hK_nn _) hL (by positivity)
  have hK_le_α4 : K_const ≤ L ^ (α / 4) := (le_max_left K_const 2).trans hL_α4_ge
  have h2z_le : 2 * z ≤ L ^ (-(α / 2)) := by
    calc 2 * z
        ≤ (64 / α) * ((24 : ℝ) ^ (3 * α / 4) * L ^ (-(3 * α / 4))) :=
          h2z_P.trans (mul_le_mul_of_nonneg_left hP_to_L (by positivity))
      _ = K_const * L ^ (-(3 * α / 4)) := by dsimp [K_const]; ring
      _ ≤ L ^ (α / 4) * L ^ (-(3 * α / 4)) :=
          mul_le_mul_of_nonneg_right hK_le_α4 (Real.rpow_nonneg hL_pos.le _)
      _ = L ^ (α / 4 + -(3 * α / 4)) := (Real.rpow_add hL_pos _ _).symm
      _ = L ^ (-(α / 2)) := by congr 1; ring
  have hz_le_half : z ≤ 1 / 2 := by
    have hneg_le1 : L ^ (-(α / 2)) ≤ 1 := by
      rw [Real.rpow_neg hL_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL_ge1 (by positivity))
    linarith
  exact (exp_le_one_add_two_mul hz_nn hz_le_half).trans (by linarith)

private theorem exists_largest_sq_prime_factor
    {n : ℕ} (hn : IsHighlyComposite n)
    (hP100 : (100 : ℝ) ≤ (n.maxPrimeFac : ℝ))
    (hlem2 : ∀ r : ℕ, r.Prime → (n.maxPrimeFac : ℝ) / 2 < (r : ℝ) →
      r ≤ n.maxPrimeFac → n.factorization r = 1)
    (hlem3 : ∀ r : ℕ, r.Prime → (r : ℝ) < 4 * Real.sqrt n.maxPrimeFac →
      2 ≤ n.factorization r)
    (hq₀_ex : ∃ q₀ : ℕ, q₀.Prime ∧ 3 * Real.sqrt n.maxPrimeFac < (q₀ : ℝ) ∧
      (q₀ : ℝ) < 4 * Real.sqrt n.maxPrimeFac) :
    ∃ q : ℕ, q.Prime ∧ 3 * Real.sqrt n.maxPrimeFac < (q : ℝ) ∧
      (q : ℝ) ≤ (n.maxPrimeFac : ℝ) / 2 ∧
      2 ≤ n.factorization q ∧
      ∀ Q : ℕ, Q.Prime → q < Q → Q ≤ n.maxPrimeFac → n.factorization Q = 1 := by
  set P := n.maxPrimeFac
  have hPR_pos : (0 : ℝ) < (P : ℝ) := by linarith
  obtain ⟨q₀, hq₀_prime, hq₀_gt, hq₀_lt4⟩ := hq₀_ex
  have h4sqrt_le_P : 4 * Real.sqrt P ≤ (P : ℝ) := by
    have hsq : (Real.sqrt P) ^ (2 : ℕ) = (P : ℝ) := Real.sq_sqrt hPR_pos.le
    nlinarith [sq_nonneg (Real.sqrt P - 4)]
  have hq₀_le_P : q₀ ≤ P := Nat.cast_le.mp (hq₀_lt4.le.trans h4sqrt_le_P)
  have hq₀_fac : 2 ≤ n.factorization q₀ := hlem3 q₀ hq₀_prime hq₀_lt4
  let S₂ : Finset ℕ := (Nat.primesLE P).filter (fun r => 2 ≤ n.factorization r)
  have hq₀_S₂ : q₀ ∈ S₂ :=
    Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hq₀_le_P, hq₀_prime⟩, hq₀_fac⟩
  let q : ℕ := S₂.max' ⟨q₀, hq₀_S₂⟩
  have hq_S₂ : q ∈ S₂ := Finset.max'_mem S₂ ⟨q₀, hq₀_S₂⟩
  have hq_primesLE : q ∈ Nat.primesLE P := (Finset.mem_filter.mp hq_S₂).1
  have hq_prime : q.Prime := Nat.prime_of_mem_primesLE hq_primesLE
  have hq_le_P : q ≤ P := Nat.le_of_mem_primesLE hq_primesLE
  have hq_fac : 2 ≤ n.factorization q := (Finset.mem_filter.mp hq_S₂).2
  have h3sqrt_lt_q : 3 * Real.sqrt P < (q : ℝ) :=
    hq₀_gt.trans_le (Nat.cast_le.mpr (Finset.le_max' S₂ q₀ hq₀_S₂))
  have hq_le_halfP : (q : ℝ) ≤ (P : ℝ) / 2 := by
    by_contra! hgt_half
    have h1 := hlem2 q hq_prime hgt_half hq_le_P
    omega
  refine ⟨q, hq_prime, h3sqrt_lt_q, hq_le_halfP, hq_fac, ?_⟩
  intro Q hQ hqQ hQP
  have hge1 : 1 ≤ n.factorization Q := one_le_factorization_of_le_maxPrimeFac hn hQ hQP
  by_contra hne1
  have hge2 : 2 ≤ n.factorization Q := by omega
  have hQ_S₂ : Q ∈ S₂ :=
    Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hQP, hQ⟩, hge2⟩
  have hQ_le_q : Q ≤ q := Finset.le_max' S₂ Q hQ_S₂
  omega

/-- **Erdős (1944) Pointwise Highly Composite Short-Gap Theorem**:
assuming `ShortIntervalPrimeHypothesis`, there exists `c > 0` such that every sufficiently large
highly composite number `n` is followed by a highly composite number `n₁` satisfying
`n < n₁ ≤ n * (1 + (Real.log n) ^ (-c))`. -/
theorem erdos_pointwise_next_hcn_gap_of_shortInterval (h_short : ShortIntervalPrimeHypothesis) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, IsHighlyComposite n →
        ∃ n₁ : ℕ, IsHighlyComposite n₁ ∧ n < n₁ ∧
          (n₁ : ℝ) ≤ (n : ℝ) * (1 + (Real.log n) ^ (-c)) := by
  obtain ⟨τ₀, hτ₀_pos, hτ₀_lt, hshort_ev⟩ := h_short
  obtain ⟨Y₀', hY₀'⟩ := eventually_atTop.mp hshort_ev
  let Y₀ : ℝ := max Y₀' 1
  have hY₀_ge1 : 1 ≤ Y₀ := le_max_right Y₀' 1
  have hshort : ∀ y : ℝ, Y₀ ≤ y → ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y + y ^ τ₀ :=
    fun y hy => hY₀' y ((le_max_left Y₀' 1).trans hy)
  let β : ℝ := 1 - τ₀
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  let α : ℝ := β / 6
  have hα_pos : 0 < α := by dsimp [α]; positivity
  refine ⟨α / 2, by positivity, ?_⟩
  obtain ⟨Xq, hXq⟩ := eventually_atTop.mp
    (eventually_exists_finset_primes_Ioc 1 (by norm_num : (0 : ℝ) < 1 / 4))
  let P_thresh : ℝ :=
    max (max ((2 * Y₀) ^ (2 : ℕ)) ((max Xq 1) ^ (2 : ℕ)))
      (max ((16 : ℝ) ^ (1 / (2 * α))) 100)
  let L_thresh : ℝ :=
    max (24 * P_thresh) ((max ((64 / α) * (24 : ℝ) ^ (3 * α / 4)) 2) ^ (4 / α))
  let N_thresh : ℕ := ⌈Real.exp L_thresh⌉₊ + 1
  filter_upwards [eventually_ge_atTop N_thresh,
    eventually_maxPrimeFac_log_bounds,
    eventually_erdos_lemma_two,
    eventually_two_le_factorization_of_lt_four_mul_sqrt] with
    n hn_ge hlem1 hlem2 hlem3 hn
  set P := n.maxPrimeFac
  have hexp_le : Real.exp L_thresh ≤ (n : ℝ) := by
    have h1 : Real.exp L_thresh ≤ (⌈Real.exp L_thresh⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp L_thresh⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans hn_ge
    linarith
  have hlogn_ge : L_thresh ≤ Real.log n := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hPR_lb : (1 / 24 : ℝ) * Real.log n ≤ (P : ℝ) := (hlem1 hn).1
  have hP_ge_thresh : P_thresh ≤ (P : ℝ) := by
    have : 24 * P_thresh ≤ Real.log n := (le_max_left _ _).trans hlogn_ge
    linarith
  have hP100 : (100 : ℝ) ≤ (P : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hP_ge_thresh
  have hPR_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hPR_ge1 : (1 : ℝ) ≤ (P : ℝ) := by linarith
  have hsqrtP_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hPR_pos
  -- Extract the largest prime factor `q` of `n` with `2 ≤ n.factorization q`
  have hq₀_ex : ∃ q₀ : ℕ, q₀.Prime ∧ 3 * Real.sqrt P < (q₀ : ℝ) ∧ (q₀ : ℝ) < 4 * Real.sqrt P := by
    have h3sqrt_ge_Xq : Xq ≤ 3 * Real.sqrt P := by
      have hsq : (max Xq 1) ^ (2 : ℕ) ≤ (P : ℝ) :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hP_ge_thresh
      have hmax_nn : 0 ≤ max Xq 1 := le_trans zero_le_one (le_max_right Xq 1)
      have hsqrt_ge : max Xq 1 ≤ Real.sqrt P := by
        rw [← Real.sqrt_sq hmax_nn]
        exact Real.sqrt_le_sqrt hsq
      linarith [le_max_left Xq 1, le_max_right Xq 1]
    obtain ⟨Sq₀, hSq₀_card, hSq₀⟩ := hXq (3 * Real.sqrt P) h3sqrt_ge_Xq
    obtain ⟨q₀, hq₀_mem⟩ := Finset.card_pos.mp (by rw [hSq₀_card]; decide)
    obtain ⟨hq₀_prime, hq₀_gt, hq₀_le⟩ := hSq₀ q₀ hq₀_mem
    exact ⟨q₀, hq₀_prime, hq₀_gt, by linarith⟩
  obtain ⟨q, hq_prime, h3sqrt_lt_q, hq_le_halfP, hq_fac, hfac_eq_one_of_Ioc⟩ :=
    exists_largest_sq_prime_factor hn hP100 (hlem2 hn) (hlem3 hn) hq₀_ex
  have hsqrt_lt_q : Real.sqrt P < (q : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  -- Power threshold `(P : ℝ) ^ (2 * α) ≥ 16` and `(P : ℝ) ^ α ≥ 4`
  have hP_2α_ge16 : (16 : ℝ) ≤ (P : ℝ) ^ (2 * α) := by
    have hbase : (16 : ℝ) ^ (1 / (2 * α)) ≤ (P : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hP_ge_thresh
    calc (16 : ℝ)
        = (16 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 16).symm
      _ = (16 : ℝ) ^ ((1 / (2 * α)) * (2 * α)) := by
          rw [one_div_mul_cancel (by positivity)]
      _ = ((16 : ℝ) ^ (1 / (2 * α))) ^ (2 * α) := Real.rpow_mul (by norm_num) _ _
      _ ≤ (P : ℝ) ^ (2 * α) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
  have hP_α_ge4 : (4 : ℝ) ≤ (P : ℝ) ^ α := by
    by_contra! hlt4
    have hsq : ((P : ℝ) ^ α) ^ (2 : ℕ) < (4 : ℝ) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ hlt4 (Real.rpow_nonneg hPR_pos.le α) (by decide)
    have heq : ((P : ℝ) ^ α) ^ (2 : ℕ) = (P : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hPR_pos.le]
      congr 1
      push_cast
      ring
    rw [heq] at hsq
    linarith
  -- Dirichlet approximation of `δ = Real.log q / Real.log P` at denominator bound `N = ⌊P ^ α⌋₊`
  let δ : ℝ := Real.log q / Real.log P
  let N : ℕ := ⌊(P : ℝ) ^ α⌋₊
  have hN_ge4 : 4 ≤ N := (Nat.le_floor_iff (by positivity)).mpr hP_α_ge4
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogP_ge1 : (1 : ℝ) ≤ Real.log P := by
    have hexp1 : Real.exp 1 ≤ (P : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at h
  have hlogP_pos : 0 < Real.log P := by linarith
  have hδ_gt_half : (1 / 2 : ℝ) < δ := by
    dsimp [δ]
    rw [lt_div_iff₀ hlogP_pos]
    have h1 : Real.log (Real.sqrt P) < Real.log q := Real.log_lt_log hsqrtP_pos hsqrt_lt_q
    rw [Real.sqrt_eq_rpow, Real.log_rpow hPR_pos] at h1
    linarith
  have hδN : 1 / (N : ℝ) ≤ δ := by
    have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
    have h14 : 1 / (N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4N
    linarith
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one hlogP_pos]
    exact Real.log_le_log hq_pos (by linarith)
  obtain ⟨s, t, hs1, hsN, _ht1, hts, happrox⟩ :=
    dirichlet_approx_pos_nat_le_self (by omega : 1 ≤ N) hδN hδ1
  have hs_le_Pα : (s : ℝ) ≤ (P : ℝ) ^ α :=
    (Nat.cast_le.mpr hsN).trans (Nat.floor_le (by positivity))
  have ht_le_Pα : (t : ℝ) ≤ (P : ℝ) ^ α :=
    (Nat.cast_le.mpr hts).trans hs_le_Pα
  have hlog_diff_abs :
      |(s : ℝ) * Real.log q - (t : ℝ) * Real.log P| ≤ 2 * (P : ℝ) ^ (-α) * Real.log P := by
    have hPα_le_2N : (P : ℝ) ^ α ≤ 2 * (N : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((P : ℝ) ^ α)
      have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
      linarith
    have hdiv : ((s : ℝ) * Real.log q - (t : ℝ) * Real.log P) / Real.log P =
        (s : ℝ) * δ - (t : ℝ) := by
      dsimp [δ]
      field_simp [hlogP_pos.ne']
    have habs1 : |(s : ℝ) * Real.log q - (t : ℝ) * Real.log P| < Real.log P / (N : ℝ) := by
      have h := mul_lt_mul_of_pos_right happrox hlogP_pos
      rw [← hdiv, abs_div, abs_of_pos hlogP_pos, div_mul_cancel₀ _ hlogP_pos.ne'] at h
      simpa [div_eq_mul_inv, mul_comm] using h
    have hinvN : 1 / (N : ℝ) ≤ 2 * (P : ℝ) ^ (-α) := by
      rw [Real.rpow_neg hPR_pos.le, ← div_eq_mul_inv]
      rw [div_le_div_iff₀ hNR_pos (Real.rpow_pos_of_pos hPR_pos α)]
      linarith
    calc |(s : ℝ) * Real.log q - (t : ℝ) * Real.log P|
        ≤ Real.log P * (1 / (N : ℝ)) := by
          have := habs1.le
          rwa [div_eq_mul_one_div] at this
      _ ≤ Real.log P * (2 * (P : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hinvN hlogP_pos.le
      _ = 2 * (P : ℝ) ^ (-α) * Real.log P := by ring
  -- Short-interval relative width bounds at scales `P` and `q`
  have hq_negβ_le : (q : ℝ) ^ (-β) ≤ (P : ℝ) ^ (-3 * α) := by
    have hP_half_le_q : (P : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact hsqrt_lt_q.le
    calc (q : ℝ) ^ (-β)
        ≤ ((P : ℝ) ^ (1 / 2 : ℝ)) ^ (-β) :=
          rpow_neg_anti (Real.rpow_pos_of_pos hPR_pos _) hP_half_le_q hβ_pos.le
      _ = (P : ℝ) ^ ((1 / 2 : ℝ) * (-β)) := (Real.rpow_mul hPR_pos.le _ _).symm
      _ = (P : ℝ) ^ (-3 * α) := by congr 1; dsimp [α]; ring
  have hP_negβ_le : (P : ℝ) ^ (-β) ≤ (P : ℝ) ^ (-3 * α) := by
    refine Real.rpow_le_rpow_of_exponent_le hPR_ge1 ?_
    dsimp [α]
    linarith
  have hP_neg2α_le : (P : ℝ) ^ (-2 * α) ≤ 1 / 16 := by
    rw [show -2 * α = -(2 * α) by ring, Real.rpow_neg hPR_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hP_2α_ge16
  let δP : ℝ := 2 * (t : ℝ) * (P : ℝ) ^ (-β)
  let δq : ℝ := 2 * (s : ℝ) * (q : ℝ) ^ (-β)
  have hδP_nn : 0 ≤ δP := by dsimp [δP]; positivity
  have hδq_nn : 0 ≤ δq := by dsimp [δq]; positivity
  have hδq_le_eighth : δq ≤ 1 / 8 := by
    dsimp [δq]
    calc 2 * (s : ℝ) * (q : ℝ) ^ (-β)
        ≤ 2 * (P : ℝ) ^ α * (P : ℝ) ^ (-3 * α) := by gcongr
      _ = 2 * ((P : ℝ) ^ α * (P : ℝ) ^ (-3 * α)) := by ring
      _ = 2 * (P : ℝ) ^ (α + -3 * α) := by rw [← Real.rpow_add hPR_pos]
      _ = 2 * (P : ℝ) ^ (-2 * α) := by congr 2; ring
      _ ≤ 2 * (1 / 16) := by linarith
      _ = 1 / 8 := by norm_num
  have hδP_le_eighth : δP ≤ 1 / 8 := by
    dsimp [δP]
    calc 2 * (t : ℝ) * (P : ℝ) ^ (-β)
        ≤ 2 * (P : ℝ) ^ α * (P : ℝ) ^ (-3 * α) := by gcongr
      _ = 2 * ((P : ℝ) ^ α * (P : ℝ) ^ (-3 * α)) := by ring
      _ = 2 * (P : ℝ) ^ (α + -3 * α) := by rw [← Real.rpow_add hPR_pos]
      _ = 2 * (P : ℝ) ^ (-2 * α) := by congr 2; ring
      _ ≤ 2 * (1 / 16) := by linarith
      _ = 1 / 8 := by norm_num
  have hwidth_P_eighth : 2 * (t : ℝ) * (P : ℝ) ^ τ₀ ≤ (P : ℝ) / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hδP_le_eighth hPR_pos.le
    have hid := mul_one_add_two_mul_rpow_neg_sub (X := (P : ℝ)) (u := (t : ℝ)) (τ₀ := τ₀) hPR_pos
    dsimp [δP, β] at hmul
    linarith
  have hwidth_q_eighth : 2 * (s : ℝ) * (q : ℝ) ^ τ₀ ≤ (q : ℝ) / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hδq_le_eighth hq_pos.le
    have hid := mul_one_add_two_mul_rpow_neg_sub (X := (q : ℝ)) (u := (s : ℝ)) (τ₀ := τ₀) hq_pos
    dsimp [δq, β] at hmul
    linarith
  have h2Y₀_le_q : 2 * Y₀ ≤ (q : ℝ) := by
    have hsq : (2 * Y₀) ^ (2 : ℕ) ≤ (P : ℝ) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hP_ge_thresh
    have h2Y₀_nn : 0 ≤ 2 * Y₀ := by linarith
    have hsqrt_ge : 2 * Y₀ ≤ Real.sqrt P := by
      rw [← Real.sqrt_sq h2Y₀_nn]
      exact Real.sqrt_le_sqrt hsq
    linarith
  -- Construct the four short-interval prime clusters `A, B, C, D`
  obtain ⟨A, hA_card, hA⟩ := exists_finset_primes_below_of_shortInterval
    hτ₀_pos hshort hq_pos.le (by linarith) s (by linarith)
  obtain ⟨B, hB_card, hB⟩ := exists_finset_primes_above_of_shortInterval
    hτ₀_pos hτ₀_lt hshort hPR_pos.le (by linarith) t (by linarith)
  obtain ⟨C, hC_card, hC⟩ := exists_finset_primes_below_of_shortInterval
    hτ₀_pos hshort hPR_pos.le (by linarith) t (by linarith)
  obtain ⟨D, hD_card, hD⟩ := exists_finset_primes_above_of_shortInterval
    hτ₀_pos hτ₀_lt hshort hq_pos.le (by linarith) s (by linarith)
  have hA_prime : ∀ r ∈ A, r.Prime := fun r hr => (hA r hr).1
  have hB_prime : ∀ P' ∈ B, P'.Prime := fun P' hP' => (hB P' hP').1
  have hC_prime : ∀ p' ∈ C, p'.Prime := fun p' hp' => (hC p' hp').1
  have hD_prime : ∀ Q ∈ D, Q.Prime := fun Q hQ => (hD Q hQ).1
  have hA_fac : ∀ r ∈ A, 2 ≤ n.factorization r := by
    intro r hr
    have hr_le_q : r ≤ q := Nat.cast_le.mp (hA r hr).2.2
    exact hq_fac.trans
      (factorization_anti_le_of_isHighlyComposite hn (hA_prime r hr) hq_prime hr_le_q)
  have hB_ndvd : ∀ P' ∈ B, ¬ P' ∣ n := by
    intro P' hP' hdvd
    have hle : (P' : ℝ) ≤ (P : ℝ) :=
      Nat.cast_le.mpr (Nat.le_maxPrimeFac hn.ne_zero (hB_prime P' hP') hdvd)
    linarith [(hB P' hP').2.1]
  have hC_fac : ∀ p' ∈ C, n.factorization p' = 1 := by
    intro p' hp'
    have hp'_gt : (7 / 8 : ℝ) * (P : ℝ) < (p' : ℝ) := by linarith [(hC p' hp').2.1]
    have hq_lt_p'_real : (q : ℝ) < (p' : ℝ) := by linarith
    have hq_lt_p' : q < p' := Nat.cast_lt.mp hq_lt_p'_real
    have hp'_le_P : p' ≤ P := Nat.cast_le.mp (hC p' hp').2.2
    exact hfac_eq_one_of_Ioc p' (hC_prime p' hp') hq_lt_p' hp'_le_P
  have hD_fac : ∀ Q ∈ D, n.factorization Q = 1 := by
    intro Q hQ
    have hq_lt_Q : q < Q := Nat.cast_lt.mp (hD Q hQ).2.1
    have hQ_le_P_real : (Q : ℝ) ≤ (P : ℝ) := by linarith [(hD Q hQ).2.2]
    have hQ_le_P : Q ≤ P := Nat.cast_le.mp hQ_le_P_real
    exact hfac_eq_one_of_Ioc Q (hD_prime Q hQ) hq_lt_Q hQ_le_P
  have hCD : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro p' hp'C hp'D
    have hgt : (7 / 8 : ℝ) * (P : ℝ) < (p' : ℝ) := by linarith [(hC p' hp'C).2.1]
    have hle : (p' : ℝ) ≤ (9 / 16 : ℝ) * (P : ℝ) := by linarith [(hD p' hp'D).2.2]
    linarith
  -- Error bounds `(s : ℝ) * δq` and `(t : ℝ) * δP`
  have hP_negα_pos : 0 < (P : ℝ) ^ (-α) := Real.rpow_pos_of_pos hPR_pos (-α)
  have hs_δq_log : (s : ℝ) * δq ≤ 2 * (P : ℝ) ^ (-α) * Real.log P := by
    have hs_δq : (s : ℝ) * δq ≤ 2 * (P : ℝ) ^ (-α) := by
      dsimp [δq]
      calc (s : ℝ) * (2 * (s : ℝ) * (q : ℝ) ^ (-β))
          = 2 * ((s : ℝ) ^ (2 : ℕ) * (q : ℝ) ^ (-β)) := by ring
        _ ≤ 2 * (((P : ℝ) ^ α) ^ (2 : ℕ) * (P : ℝ) ^ (-3 * α)) := by gcongr
        _ = 2 * ((P : ℝ) ^ (2 * α) * (P : ℝ) ^ (-3 * α)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hPR_pos.le]
            congr 3
            push_cast
            ring
        _ = 2 * (P : ℝ) ^ (2 * α + -3 * α) := by rw [← Real.rpow_add hPR_pos]
        _ = 2 * (P : ℝ) ^ (-α) := by congr 2; ring
    calc (s : ℝ) * δq ≤ (2 * (P : ℝ) ^ (-α)) * 1 := by linarith
      _ ≤ (2 * (P : ℝ) ^ (-α)) * Real.log P :=
          mul_le_mul_of_nonneg_left hlogP_ge1 (by positivity)
  have ht_δP_log : (t : ℝ) * δP ≤ 2 * (P : ℝ) ^ (-α) * Real.log P := by
    have ht_δP : (t : ℝ) * δP ≤ 2 * (P : ℝ) ^ (-α) := by
      dsimp [δP]
      calc (t : ℝ) * (2 * (t : ℝ) * (P : ℝ) ^ (-β))
          = 2 * ((t : ℝ) ^ (2 : ℕ) * (P : ℝ) ^ (-β)) := by ring
        _ ≤ 2 * (((P : ℝ) ^ α) ^ (2 : ℕ) * (P : ℝ) ^ (-3 * α)) := by gcongr
        _ = 2 * ((P : ℝ) ^ (2 * α) * (P : ℝ) ^ (-3 * α)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hPR_pos.le]
            congr 3
            push_cast
            ring
        _ = 2 * (P : ℝ) ^ (2 * α + -3 * α) := by rw [← Real.rpow_add hPR_pos]
        _ = 2 * (P : ℝ) ^ (-α) := by congr 2; ring
    calc (t : ℝ) * δP ≤ (2 * (P : ℝ) ^ (-α)) * 1 := by linarith
      _ ≤ (2 * (P : ℝ) ^ (-α)) * Real.log P :=
          mul_le_mul_of_nonneg_left hlogP_ge1 (by positivity)
  have hexp_bound :
      Real.exp (8 * (P : ℝ) ^ (-α) * Real.log P) ≤ 1 + (Real.log n) ^ (-(α / 2)) :=
    exp_eight_mul_rpow_neg_mul_log_le hα_pos hPR_ge1 hPR_lb
      ((le_max_right _ _).trans hlogn_ge)
  -- Apply `dual_swap_strict_divisor_gain` and conclude in whichever case strictly increases `σ 0`
  rcases dual_swap_strict_divisor_gain hn.1 hs1 hA_card hB_card hC_card hD_card
      hA_prime hA_fac hB_prime hB_ndvd hC_prime hC_fac hD_prime hD_fac hCD with hσ₁ | hσ₂
  · have hA_dvd : ∀ r ∈ A, r ∣ n := fun r hr =>
      ((hA_prime r hr).dvd_iff_one_le_factorization hn.ne_zero).mpr (by linarith [hA_fac r hr])
    have hm₁_exp := perturbation_le_mul_exp_of_shortInterval hn.1 hA_prime hA_dvd hB_prime
      hPR_pos hq_pos hδP_nn hδq_nn (hδq_le_eighth.trans (by norm_num))
      (fun P' hP' => by rw [mul_one_add_two_mul_rpow_neg_sub hPR_pos]; exact (hB P' hP').2.2)
      (fun r hr => by rw [mul_one_sub_two_mul_rpow_neg_sub hq_pos]; exact (hA r hr).2.1.le)
      (z := 8 * (P : ℝ) ^ (-α) * Real.log P)
      (by
        rw [hB_card, hA_card]
        linarith [(abs_le.mp hlog_diff_abs).1])
    have hm₁_le : (((n / ∏ r ∈ A, r) * ∏ P' ∈ B, P' : ℕ) : ℝ) ≤
        (n : ℝ) * (1 + (Real.log n) ^ (-(α / 2))) :=
      hm₁_exp.trans (mul_le_mul_of_nonneg_left hexp_bound (Nat.cast_nonneg n))
    obtain ⟨n₁, hn₁_hc, hn_lt_n₁, hn₁_le_m₁⟩ :=
      exists_highlyComposite_Ioc_of_lt_sigma hn le_rfl hσ₁
    exact ⟨n₁, hn₁_hc, hn_lt_n₁, (Nat.cast_le.mpr hn₁_le_m₁).trans hm₁_le⟩
  · have hC_dvd : ∀ p' ∈ C, p' ∣ n := fun p' hp' =>
      ((hC_prime p' hp').dvd_iff_one_le_factorization hn.ne_zero).mpr (by rw [hC_fac p' hp'])
    have hm₂_exp := perturbation_le_mul_exp_of_shortInterval hn.1 hC_prime hC_dvd hD_prime
      hq_pos hPR_pos hδq_nn hδP_nn (hδP_le_eighth.trans (by norm_num))
      (fun Q hQ => by rw [mul_one_add_two_mul_rpow_neg_sub hq_pos]; exact (hD Q hQ).2.2)
      (fun p' hp' => by rw [mul_one_sub_two_mul_rpow_neg_sub hPR_pos]; exact (hC p' hp').2.1.le)
      (z := 8 * (P : ℝ) ^ (-α) * Real.log P)
      (by
        rw [hD_card, hC_card]
        linarith [(abs_le.mp hlog_diff_abs).2])
    have hm₂_le : (((n / ∏ p' ∈ C, p') * ∏ Q ∈ D, Q : ℕ) : ℝ) ≤
        (n : ℝ) * (1 + (Real.log n) ^ (-(α / 2))) :=
      hm₂_exp.trans (mul_le_mul_of_nonneg_left hexp_bound (Nat.cast_nonneg n))
    obtain ⟨n₁, hn₁_hc, hn_lt_n₁, hn₁_le_m₂⟩ :=
      exists_highlyComposite_Ioc_of_lt_sigma hn le_rfl hσ₂
    exact ⟨n₁, hn₁_hc, hn_lt_n₁, (Nat.cast_le.mpr hn₁_le_m₂).trans hm₂_le⟩

/-! ### 4. Erdős (1944) Main Counting Lower Bound `Q(x) ≥ (log x)^(1 + c)` -/

/-- For every `y ≥ 1`, there exists a highly composite number `m₀` in `(y, 2 * y]`. -/
private theorem exists_highlyComposite_Ioc_real_two_mul {y : ℝ} (hy : 1 ≤ y) :
    ∃ m₀ : ℕ, IsHighlyComposite m₀ ∧ y < (m₀ : ℝ) ∧ (m₀ : ℝ) ≤ 2 * y := by
  let S : Finset ℕ := (Finset.Icc 1 ⌊y⌋₊).filter IsHighlyComposite
  have h1_mem : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, isHighlyComposite_one⟩
    exact (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hy)
  let n_prev : ℕ := S.max' ⟨1, h1_mem⟩
  have hn_prev_mem : n_prev ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
  have hn_prev_hc : IsHighlyComposite n_prev := (Finset.mem_filter.mp hn_prev_mem).2
  have hn_prev_le : (n_prev : ℝ) ≤ y :=
    (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_prev_mem).1).2
  obtain ⟨m₀, hm₀_hc, hlt, hle2⟩ := exists_highlyComposite_Ioc_two_mul hn_prev_hc
  have hm₀_gt : y < (m₀ : ℝ) := by
    by_contra! hm₀_le
    have hm₀_S : m₀ ∈ S :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm₀_hc.1, (Nat.le_floor_iff (by linarith)).mpr hm₀_le⟩, hm₀_hc⟩
    have := Finset.le_max' S m₀ hm₀_S
    omega
  have hm₀_le2 : (m₀ : ℝ) ≤ 2 * y := by
    have hcast : (m₀ : ℝ) ≤ ((2 * n_prev : ℕ) : ℝ) := Nat.cast_le.mpr hle2
    push_cast at hcast
    linarith
  exact ⟨m₀, hm₀_hc, hm₀_gt, hm₀_le2⟩

/-- **Erdős (1944) Main Counting Lower Bound**:
assuming `ShortIntervalPrimeHypothesis`, there exists `c > 0` such that
`(Real.log x) ^ (1 + c) ≤ (highlyCompositeCount x : ℝ)` for all sufficiently large `x : ℝ`. -/
theorem erdos_1944_lower_bound_of_shortInterval (h_short : ShortIntervalPrimeHypothesis) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (1 + c) ≤ (highlyCompositeCount x : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hgap_ev⟩ := erdos_pointwise_next_hcn_gap_of_shortInterval h_short
  obtain ⟨N₀', hN₀'⟩ := eventually_atTop.mp hgap_ev
  let N₀ : ℕ := max N₀' 3
  have hgap : ∀ n : ℕ, N₀ ≤ n → IsHighlyComposite n →
      ∃ n₁ : ℕ, IsHighlyComposite n₁ ∧ n < n₁ ∧
        (n₁ : ℝ) ≤ (n : ℝ) * (1 + (Real.log n) ^ (-c₀)) :=
    fun n hn => hN₀' n ((le_max_left N₀' 3).trans hn)
  let c : ℝ := c₀ / 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc_pos, ?_⟩
  let X₀ : ℝ :=
    max (max ((N₀ : ℝ) ^ (2 : ℕ)) 16) (Real.exp ((4 * (2 : ℝ) ^ c₀) ^ (1 / c)))
  filter_upwards [eventually_ge_atTop X₀] with x hx
  have hx16 : (16 : ℝ) ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_pos : 0 < x := by linarith
  have hsqrtx_ge4 : 4 ≤ Real.sqrt x := by
    have : (4 : ℝ) ^ (2 : ℕ) ≤ x := by linarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt this
  have hN₀_le_sqrtx : (N₀ : ℝ) ≤ Real.sqrt x := by
    have hsq : (N₀ : ℝ) ^ (2 : ℕ) ≤ x :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hx
    rw [← Real.sqrt_sq (Nat.cast_nonneg N₀)]
    exact Real.sqrt_le_sqrt hsq
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h4log2_le_logx : 4 * Real.log 2 ≤ Real.log x := by
    have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ x :=
      calc (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
        _ ≤ x := hx16
    have h := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  obtain ⟨m₀, hm₀_hc, hm₀_gt, hm₀_le2⟩ :=
    exists_highlyComposite_Ioc_real_two_mul (y := Real.sqrt x) (by linarith)
  have hN₀_le_m₀ : N₀ ≤ m₀ := Nat.cast_le.mp (hN₀_le_sqrtx.trans hm₀_gt.le)
  have hlog_m₀_gt : (1 / 2 : ℝ) * Real.log x < Real.log m₀ := by
    have h := Real.log_lt_log (by linarith) hm₀_gt
    rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos] at h
    linarith
  have hlog_m₀_le : Real.log m₀ ≤ (3 / 4 : ℝ) * Real.log x := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hm₀_hc.pos) hm₀_le2
    rw [Real.log_mul two_ne_zero (by linarith), Real.sqrt_eq_rpow, Real.log_rpow hx_pos] at h
    linarith
  let δ_x : ℝ := ((1 / 2 : ℝ) * Real.log x) ^ (-c₀)
  have hδ_x_pos : 0 < δ_x := Real.rpow_pos_of_pos (by positivity) (-c₀)
  -- Inductive step building a chain of `k + 1` highly composite numbers starting at `m₀`
  have hchain : ∀ k : ℕ, ∃ m : ℕ,
      IsHighlyComposite m ∧ m₀ ≤ m ∧
        Real.log m ≤ (3 / 4 : ℝ) * Real.log x + (k : ℝ) * δ_x ∧
        k + 1 ≤ highlyCompositeCount (m : ℝ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨m₀, hm₀_hc, le_rfl, ?_, ?_⟩
      · simpa using hlog_m₀_le
      · exact highlyCompositeCount_pos (Nat.one_le_cast.mpr hm₀_hc.1)
    | succ k ih =>
      obtain ⟨m, hm_hc, hm₀_m, hlog_m, hcount_m⟩ := ih
      obtain ⟨m', hm'_hc, hm_lt, hm'_le⟩ := hgap m (hN₀_le_m₀.trans hm₀_m) hm_hc
      have hlog_m_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log m :=
        hlog_m₀_gt.le.trans (Real.log_le_log (Nat.cast_pos.mpr hm₀_hc.pos) (Nat.cast_le.mpr hm₀_m))
      have hstep_δ : (Real.log m) ^ (-c₀) ≤ δ_x :=
        rpow_neg_anti (by positivity) hlog_m_ge hc₀_pos.le
      have hm'_le_δ : (m' : ℝ) ≤ (m : ℝ) * (1 + δ_x) :=
        hm'_le.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m))
      have hlog_m' : Real.log m' ≤ (3 / 4 : ℝ) * Real.log x + ((k + 1 : ℕ) : ℝ) * δ_x := by
        have h1 := Real.log_le_log (Nat.cast_pos.mpr hm'_hc.pos) hm'_le_δ
        rw [Real.log_mul (Nat.cast_ne_zero.mpr hm_hc.ne_zero) (by positivity)] at h1
        have h2 : Real.log (1 + δ_x) ≤ δ_x := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + δ_x)]
        push_cast
        linarith
      have hcount_m' : (k + 1) + 1 ≤ highlyCompositeCount (m' : ℝ) := by
        have hinc := highlyCompositeCount_add_one_le_of_lt hm'_hc hm_lt
        omega
      exact ⟨m', hm'_hc, hm₀_m.trans hm_lt.le, hlog_m', hcount_m'⟩
  let K : ℕ := ⌊(1 / 4 : ℝ) * Real.log x / δ_x⌋₊
  obtain ⟨mK, hmK_hc, _, hlog_mK, hcount_mK⟩ := hchain K
  have hK_mul : (K : ℝ) * δ_x ≤ (1 / 4 : ℝ) * Real.log x := by
    have hfl : (K : ℝ) ≤ (1 / 4 : ℝ) * Real.log x / δ_x := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hδ_x_pos).mp hfl
  have hlog_mK_le_x : Real.log mK ≤ Real.log x := by linarith
  have hmK_le_x : (mK : ℝ) ≤ x := by
    rw [← Real.exp_log (Nat.cast_pos.mpr hmK_hc.pos), ← Real.exp_log hx_pos]
    exact Real.exp_le_exp.mpr hlog_mK_le_x
  have hK1_le_Q : ((K + 1 : ℕ) : ℝ) ≤ (highlyCompositeCount x : ℝ) :=
    Nat.cast_le.mpr (hcount_mK.trans (highlyCompositeCount_mono hmK_le_x))
  have hK1_gt : (1 / 4 : ℝ) * Real.log x / δ_x < ((K + 1 : ℕ) : ℝ) := by
    simpa [K] using Nat.lt_floor_add_one ((1 / 4 : ℝ) * Real.log x / δ_x)
  have hquot_eq :
      (1 / 4 : ℝ) * Real.log x / δ_x =
        (((1 / 4 : ℝ) * ((2 : ℝ) ^ c₀)⁻¹) * (Real.log x) ^ c) * (Real.log x) ^ (1 + c) := by
    dsimp [δ_x]
    rw [Real.rpow_neg (by positivity), div_inv_eq_mul,
      Real.mul_rpow (by norm_num) hlogx_pos.le,
      show (1 / 2 : ℝ) ^ c₀ = ((2 : ℝ) ^ c₀)⁻¹ by
        rw [one_div, Real.inv_rpow (by norm_num)]]
    have hpow_split :
        Real.log x * (Real.log x) ^ c₀ = (Real.log x) ^ c * (Real.log x) ^ (1 + c) := by
      calc Real.log x * (Real.log x) ^ c₀
          = (Real.log x) ^ (1 : ℝ) * (Real.log x) ^ c₀ := by rw [Real.rpow_one]
        _ = (Real.log x) ^ (1 + c₀) := (Real.rpow_add hlogx_pos 1 c₀).symm
        _ = (Real.log x) ^ (c + (1 + c)) := by congr 1; dsimp [c]; ring
        _ = (Real.log x) ^ c * (Real.log x) ^ (1 + c) := Real.rpow_add hlogx_pos c (1 + c)
    calc (1 / 4 : ℝ) * Real.log x * (((2 : ℝ) ^ c₀)⁻¹ * (Real.log x) ^ c₀)
        = ((1 / 4 : ℝ) * ((2 : ℝ) ^ c₀)⁻¹) * (Real.log x * (Real.log x) ^ c₀) := by ring
      _ = (((1 / 4 : ℝ) * ((2 : ℝ) ^ c₀)⁻¹) * (Real.log x) ^ c) * (Real.log x) ^ (1 + c) := by
          rw [hpow_split]; ring
  have hlogx_c_ge : 4 * (2 : ℝ) ^ c₀ ≤ (Real.log x) ^ c := by
    have hexp_c : Real.exp ((4 * (2 : ℝ) ^ c₀) ^ (1 / c)) ≤ x :=
      (le_max_right _ _).trans hx
    have hlog_ge : (4 * (2 : ℝ) ^ c₀) ^ (1 / c) ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_c
      rwa [Real.log_exp] at h
    calc 4 * (2 : ℝ) ^ c₀
        = (4 * (2 : ℝ) ^ c₀) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (4 * (2 : ℝ) ^ c₀) ^ ((1 / c) * c) := by
          rw [one_div_mul_cancel hc_pos.ne']
      _ = ((4 * (2 : ℝ) ^ c₀) ^ (1 / c)) ^ c := Real.rpow_mul (by positivity) _ _
      _ ≤ (Real.log x) ^ c := Real.rpow_le_rpow (by positivity) hlog_ge hc_pos.le
  have hfactor_ge1 : 1 ≤ ((1 / 4 : ℝ) * ((2 : ℝ) ^ c₀)⁻¹) * (Real.log x) ^ c := by
    have h2c_pos : 0 < (2 : ℝ) ^ c₀ := Real.rpow_pos_of_pos two_pos c₀
    calc (1 : ℝ)
        = ((2 : ℝ) ^ c₀)⁻¹ * (2 : ℝ) ^ c₀ := (inv_mul_cancel₀ h2c_pos.ne').symm
      _ = ((1 / 4 : ℝ) * ((2 : ℝ) ^ c₀)⁻¹) * (4 * (2 : ℝ) ^ c₀) := by ring
      _ ≤ ((1 / 4 : ℝ) * ((2 : ℝ) ^ c₀)⁻¹) * (Real.log x) ^ c :=
          mul_le_mul_of_nonneg_left hlogx_c_ge (by positivity)
  have hmain_le : (Real.log x) ^ (1 + c) ≤ (1 / 4 : ℝ) * Real.log x / δ_x := by
    rw [hquot_eq]
    calc (Real.log x) ^ (1 + c)
        = 1 * (Real.log x) ^ (1 + c) := (one_mul _).symm
      _ ≤ (((1 / 4 : ℝ) * ((2 : ℝ) ^ c₀)⁻¹) * (Real.log x) ^ c) * (Real.log x) ^ (1 + c) :=
          mul_le_mul_of_nonneg_right hfactor_ge1 (Real.rpow_nonneg hlogx_pos.le _)
  exact hmain_le.trans (hK1_gt.le.trans hK1_le_Q)

end Erdos381
