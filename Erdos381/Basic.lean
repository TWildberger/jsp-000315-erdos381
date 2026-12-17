module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Foundations of Highly Composite Numbers & Ramanujan–Erdős Structural Lemmas

This module develops the foundational theory of Ramanujan's (1915) highly composite numbers
and proves Lemmas 1–3 of Erdős (1944), *On highly composite numbers*, J. London Math. Soc. **19**,
130–133, using only stock Mathlib:

1. **Core Definitions, `Finset` Characterizations & Small Base Cases:**
   `IsHighlyComposite`, `highlyCompositeCount`, decidability, exact `Finset` counting formula,
   monotonicity, and base cases (`1, 2, 4, 6, 12, 24, 36, 48, 60`).
2. **Divisor-Record Projection & Interval Existence Engine:**
   `leastDivisorRecord`, the stepping-stone theorem `exists_highlyComposite_Ioc`, Ramanujan's
   dyadic existence theorem `exists_highlyComposite_Ioc_two_mul`, infinitude, and the baseline
   logarithmic count `⌊log₂ x⌋₊ + 1 ≤ highlyCompositeCount x`.
3. **Factorization Product Formula, Prime-Swap Ratios & Exponent Monotonicity:**
   `sigma_zero_eq_prod_factorization`, single- and multi-prime divisor ratio identities,
   exponent monotonicity `factorization_anti_of_isHighlyComposite`, consecutive prime support
   `prime_dvd_of_le_maxPrimeFac`, and primorial divisibility `primorial_maxPrimeFac_le`.
4. **Erdős (1944) Lemma 1 via Bertrand & Chebyshev:**
   Sharp prime-power ceiling `pow_factorization_lt_maxPrime_pow` (`q ^ κ_q < P ^ 4 ≤ P ^ 6`)
   and explicit two-sided logarithmic bounds `c₁ * log n ≤ P ≤ c₂ * log n` on `P = n.maxPrimeFac`.
5. **Erdős (1944) Lemmas 2 & 3:**
   Explicit Bertrand proof of Lemma 2 (`P / 2 < q ≤ P → κ_q = 1` for `P ≥ 512`) and
   short-interval prime proof of Lemma 3 (`2 √P < q < 4 √P → κ_q = 2` for large `n`).
-/

@[expose] public section

open Filter
open scoped ArithmeticFunction.sigma BigOperators

namespace Erdos381

/-! ### 1. Core Definitions, Finset Characterizations, and Base Examples -/

/-- A positive integer `n` is *highly composite* (Ramanujan 1915; OEIS A002182) if `1 ≤ n` and every
positive integer `m < n` has strictly fewer divisors: `σ 0 m < σ 0 n`. (Note: requiring `1 ≤ m` avoids
`m = 0`, where `Nat.divisors 0 = ∅` gives `σ 0 0 = 0`.) -/
def IsHighlyComposite (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → σ 0 m < σ 0 n

/-- `highlyCompositeCount x` (`Q(x)`) counts the highly composite numbers in `[1, x]`. -/
noncomputable def highlyCompositeCount (x : ℝ) : ℕ :=
  {n : ℕ | IsHighlyComposite n ∧ (n : ℝ) ≤ x}.ncard

theorem IsHighlyComposite.one_le {n : ℕ} (hn : IsHighlyComposite n) : 1 ≤ n :=
  hn.1

theorem IsHighlyComposite.pos {n : ℕ} (hn : IsHighlyComposite n) : 0 < n :=
  hn.1

theorem IsHighlyComposite.ne_zero {n : ℕ} (hn : IsHighlyComposite n) : n ≠ 0 :=
  Nat.pos_iff_ne_zero.mp hn.1

theorem IsHighlyComposite.sigma_zero_lt {n m : ℕ} (hn : IsHighlyComposite n)
    (hm : 1 ≤ m) (hmn : m < n) : σ 0 m < σ 0 n :=
  hn.2 m hm hmn

/-- `σ 0 n` equals the cardinality of `n.divisors`. -/
theorem sigma_zero_eq_card_divisors (n : ℕ) : σ 0 n = n.divisors.card :=
  ArithmeticFunction.sigma_zero_apply n

/-- Characterization of `IsHighlyComposite` directly in terms of `Nat.divisors.card`. -/
theorem isHighlyComposite_iff_divisors_card {n : ℕ} :
    IsHighlyComposite n ↔
      1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → m.divisors.card < n.divisors.card := by
  simp only [IsHighlyComposite, sigma_zero_eq_card_divisors]

/-- Computable `Decidable` instance for `IsHighlyComposite`, enabling kernel evaluation via `decide`. -/
instance instDecidableIsHighlyComposite (n : ℕ) : Decidable (IsHighlyComposite n) :=
  decidable_of_iff (1 ≤ n ∧ ∀ m < n, 1 ≤ m → m.divisors.card < n.divisors.card) <| by
    rw [isHighlyComposite_iff_divisors_card]
    exact and_congr_right' ⟨fun h m hm1 hmn => h m hmn hm1, fun h m hmn hm1 => h m hm1 hmn⟩

theorem not_isHighlyComposite_zero : ¬ IsHighlyComposite 0 := by decide

theorem isHighlyComposite_one : IsHighlyComposite 1 := by decide

theorem isHighlyComposite_two : IsHighlyComposite 2 := by decide

theorem not_isHighlyComposite_three : ¬ IsHighlyComposite 3 := by decide

theorem isHighlyComposite_four : IsHighlyComposite 4 := by decide

theorem isHighlyComposite_six : IsHighlyComposite 6 := by decide

theorem isHighlyComposite_twelve : IsHighlyComposite 12 := by decide

theorem isHighlyComposite_twenty_four : IsHighlyComposite 24 := by decide

theorem isHighlyComposite_thirty_six : IsHighlyComposite 36 := by decide

theorem isHighlyComposite_forty_eight : IsHighlyComposite 48 := by decide

theorem isHighlyComposite_sixty : IsHighlyComposite 60 := by decide

/-- If `n` is highly composite and `1 ≤ m` satisfies `σ 0 n ≤ σ 0 m`, then `n ≤ m`. -/
theorem IsHighlyComposite.le_of_sigma_zero_le {n m : ℕ} (hn : IsHighlyComposite n)
    (hm : 1 ≤ m) (hσ : σ 0 n ≤ σ 0 m) : n ≤ m := by
  by_contra hlt
  exact (hn.2 m hm (Nat.lt_of_not_ge hlt)).not_ge hσ

/-- If `n` is highly composite and `σ 0 n < σ 0 m`, then `n < m`. -/
theorem IsHighlyComposite.lt_of_sigma_zero_lt {n m : ℕ} (hn : IsHighlyComposite n)
    (hσ : σ 0 n < σ 0 m) : n < m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hσ
  have hle : n ≤ m := hn.le_of_sigma_zero_le (Nat.one_le_iff_ne_zero.mpr hm0) hσ.le
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact (lt_irrefl _ hσ).elim
  · exact hlt

/-- The set of highly composite numbers `≤ x` equals the coercion of
`(Finset.Icc 1 ⌊x⌋₊).filter IsHighlyComposite` for all `x : ℝ`. -/
theorem setOf_isHighlyComposite_le_eq_coe_finset (x : ℝ) :
    {n : ℕ | IsHighlyComposite n ∧ (n : ℝ) ≤ x} =
      ↑((Finset.Icc 1 ⌊x⌋₊).filter IsHighlyComposite) := by
  ext n
  simp only [Set.mem_ofPred, Finset.coe_filter, Finset.mem_Icc]
  rcases lt_or_ge x 0 with hx | hx
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hx.le
    rw [hfl]
    constructor
    · rintro ⟨hn, hnx⟩
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn.1
      linarith
    · rintro ⟨⟨h1, h0⟩, _⟩
      omega
  · constructor
    · rintro ⟨hn, hnx⟩
      exact ⟨⟨hn.1, (Nat.le_floor_iff hx).mpr hnx⟩, hn⟩
    · rintro ⟨⟨_, hn_fl⟩, hn⟩
      exact ⟨hn, (Nat.le_floor_iff hx).mp hn_fl⟩

/-- `Finset` characterization of `highlyCompositeCount x` valid for all `x : ℝ`. -/
theorem highlyCompositeCount_eq_card_filter (x : ℝ) :
    highlyCompositeCount x = ((Finset.Icc 1 ⌊x⌋₊).filter IsHighlyComposite).card := by
  rw [highlyCompositeCount, setOf_isHighlyComposite_le_eq_coe_finset, Set.ncard_coe_finset]

/-- `Finset` characterization of `highlyCompositeCount x` for `0 ≤ x`. -/
theorem highlyCompositeCount_eq_card_filter_of_nonneg {x : ℝ} (_hx : 0 ≤ x) :
    highlyCompositeCount x = ((Finset.Icc 1 ⌊x⌋₊).filter IsHighlyComposite).card :=
  highlyCompositeCount_eq_card_filter x

/-- `Finset` characterization of `highlyCompositeCount` at natural arguments. -/
theorem highlyCompositeCount_natCast (N : ℕ) :
    highlyCompositeCount (N : ℝ) = ((Finset.Icc 1 N).filter IsHighlyComposite).card := by
  rw [highlyCompositeCount_eq_card_filter, Nat.floor_natCast]

/-- Finiteness of the set of highly composite numbers `≤ x`. -/
theorem finite_setOf_isHighlyComposite_le (x : ℝ) :
    {n : ℕ | IsHighlyComposite n ∧ (n : ℝ) ≤ x}.Finite := by
  rw [setOf_isHighlyComposite_le_eq_coe_finset]
  exact Finset.finite_toSet _

theorem highlyCompositeCount_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) :
    highlyCompositeCount x = 0 := by
  rw [highlyCompositeCount_eq_card_filter, Nat.floor_eq_zero.mpr hx]
  simp

@[simp]
theorem highlyCompositeCount_one : highlyCompositeCount 1 = 1 := by
  have h := highlyCompositeCount_natCast 1
  norm_num at h
  rw [h]
  decide

/-- `highlyCompositeCount` is monotone on `ℝ`. -/
theorem highlyCompositeCount_mono : Monotone highlyCompositeCount := by
  intro x y hxy
  simp only [highlyCompositeCount_eq_card_filter]
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)

theorem highlyCompositeCount_pos {x : ℝ} (hx : 1 ≤ x) : 0 < highlyCompositeCount x := by
  have h1 : highlyCompositeCount 1 ≤ highlyCompositeCount x := highlyCompositeCount_mono hx
  rw [highlyCompositeCount_one] at h1
  omega

/-! ### 2. Divisor-Record Projection & Interval Existence Engine -/

/-- Every positive integer has at least one divisor (`0 < σ 0 n`). -/
theorem sigma_zero_pos {n : ℕ} (hn : 1 ≤ n) : 0 < σ 0 n :=
  ArithmeticFunction.sigma_pos 0 n (Nat.pos_iff_ne_zero.mp hn)

/-- Multiplying a positive integer `n` by any `k > 1` strictly increases its number of divisors. -/
theorem sigma_zero_mul_gt_of_one_lt {k n : ℕ} (hk : 1 < k) (hn : 1 ≤ n) :
    σ 0 n < σ 0 (k * n) := by
  rw [sigma_zero_eq_card_divisors, sigma_zero_eq_card_divisors]
  have hkn0 : k * n ≠ 0 := by positivity
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨dvd_mul_of_dvd_right hd.1 k, hkn0⟩
  · intro heq
    have hmem : k * n ∈ (k * n).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hkn0⟩
    rw [← heq] at hmem
    have hle : k * n ≤ n := Nat.divisor_le hmem
    have hlt : n < k * n := lt_mul_of_one_lt_left hn hk
    omega

/-- Doubling a positive integer strictly increases its divisor count: `σ 0 n < σ 0 (2 * n)`. -/
theorem sigma_zero_two_mul_gt {n : ℕ} (hn : 1 ≤ n) : σ 0 n < σ 0 (2 * n) :=
  sigma_zero_mul_gt_of_one_lt one_lt_two hn

/-- `leastDivisorRecord m hm` is the smallest positive integer `k` whose divisor count is at least
`σ 0 m`. Because it achieves a new divisor-count record for the first time, it is always
highly composite. -/
def leastDivisorRecord (m : ℕ) (hm : 1 ≤ m) : ℕ :=
  Nat.find (⟨m, hm, le_rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ σ 0 m ≤ σ 0 k)

theorem one_le_leastDivisorRecord (m : ℕ) (hm : 1 ≤ m) : 1 ≤ leastDivisorRecord m hm :=
  (Nat.find_spec (⟨m, hm, le_rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ σ 0 m ≤ σ 0 k)).1

theorem leastDivisorRecord_le (m : ℕ) (hm : 1 ≤ m) : leastDivisorRecord m hm ≤ m :=
  Nat.find_min' (⟨m, hm, le_rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ σ 0 m ≤ σ 0 k) ⟨hm, le_rfl⟩

theorem sigma_zero_le_leastDivisorRecord (m : ℕ) (hm : 1 ≤ m) :
    σ 0 m ≤ σ 0 (leastDivisorRecord m hm) :=
  (Nat.find_spec (⟨m, hm, le_rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ σ 0 m ≤ σ 0 k)).2

theorem leastDivisorRecord_min {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hσ : σ 0 m ≤ σ 0 k) :
    leastDivisorRecord m hm ≤ k :=
  Nat.find_min' (⟨m, hm, le_rfl⟩ : ∃ j : ℕ, 1 ≤ j ∧ σ 0 m ≤ σ 0 j) ⟨hk, hσ⟩

/-- `leastDivisorRecord m hm` is always highly composite. -/
theorem isHighlyComposite_leastDivisorRecord (m : ℕ) (hm : 1 ≤ m) :
    IsHighlyComposite (leastDivisorRecord m hm) := by
  refine ⟨one_le_leastDivisorRecord m hm, fun j hj1 hj_lt => ?_⟩
  have hnot := Nat.find_min (⟨m, hm, le_rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ σ 0 m ≤ σ 0 k) hj_lt
  have hlt : σ 0 j < σ 0 m := by
    by_contra hge
    exact hnot ⟨hj1, Nat.le_of_not_lt hge⟩
  exact hlt.trans_le (sigma_zero_le_leastDivisorRecord m hm)

theorem leastDivisorRecord_eq_self_of_isHighlyComposite {n : ℕ} (hn : IsHighlyComposite n) :
    leastDivisorRecord n hn.1 = n :=
  le_antisymm (leastDivisorRecord_le n hn.1)
    (hn.le_of_sigma_zero_le (one_le_leastDivisorRecord n hn.1)
      (sigma_zero_le_leastDivisorRecord n hn.1))

/-- **Stepping-Stone Existence Lemma** (without needing `n < m` as an explicit hypothesis):
if `n` is highly composite and `m ≤ B` satisfies `σ 0 n < σ 0 m`, then there exists a highly
composite `n' ∈ (n, B]`. -/
theorem exists_highlyComposite_Ioc_of_lt_sigma {n m B : ℕ} (hn : IsHighlyComposite n)
    (hmB : m ≤ B) (hσ : σ 0 n < σ 0 m) :
    ∃ n', IsHighlyComposite n' ∧ n < n' ∧ n' ≤ B := by
  have hm1 : 1 ≤ m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp at hσ
    · exact Nat.one_le_iff_ne_zero.mpr hm0
  refine ⟨leastDivisorRecord m hm1, isHighlyComposite_leastDivisorRecord m hm1, ?_, ?_⟩
  · exact hn.lt_of_sigma_zero_lt (hσ.trans_le (sigma_zero_le_leastDivisorRecord m hm1))
  · exact (leastDivisorRecord_le m hm1).trans hmB

/-- **Stepping-Stone Existence Lemma**: if `n` is highly composite and there is a witness `m`
with `n < m`, `m ≤ B`, and `σ 0 n < σ 0 m`, then there exists a highly composite `n' ∈ (n, B]`. -/
theorem exists_highlyComposite_Ioc {n m B : ℕ} (hn : IsHighlyComposite n)
    (_hnm : n < m) (hmB : m ≤ B) (hσ : σ 0 n < σ 0 m) :
    ∃ n', IsHighlyComposite n' ∧ n < n' ∧ n' ≤ B :=
  exists_highlyComposite_Ioc_of_lt_sigma hn hmB hσ

/-- **Ramanujan's Dyadic Interval Lemma**: if `n` is highly composite, there is a highly composite
number `n'` satisfying `n < n' ≤ 2 * n`. -/
theorem exists_highlyComposite_Ioc_two_mul {n : ℕ} (hn : IsHighlyComposite n) :
    ∃ n', IsHighlyComposite n' ∧ n < n' ∧ n' ≤ 2 * n :=
  exists_highlyComposite_Ioc hn (lt_mul_of_one_lt_left hn.1 one_lt_two) le_rfl
    (sigma_zero_two_mul_gt hn.1)

/-- Arbitrarily large highly composite numbers exist. -/
theorem exists_gt_isHighlyComposite (N : ℕ) : ∃ n, IsHighlyComposite n ∧ N < n := by
  induction N with
  | zero => exact ⟨1, isHighlyComposite_one, Nat.zero_lt_one⟩
  | succ N ih =>
    obtain ⟨n, hn, hNn⟩ := ih
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hNn) with hlt | rfl
    · exact ⟨n, hn, hlt⟩
    · obtain ⟨n', hn', hlt, _⟩ := exists_highlyComposite_Ioc_two_mul hn
      exact ⟨n', hn', hlt⟩

/-- The set of highly composite numbers is infinite. -/
theorem infinite_setOf_isHighlyComposite : {n : ℕ | IsHighlyComposite n}.Infinite :=
  Set.infinite_iff_exists_gt.mpr exists_gt_isHighlyComposite

/-- Each strictly larger highly composite number `n' > n` increments `highlyCompositeCount` by at
least `1`. -/
theorem highlyCompositeCount_add_one_le_of_lt {n n' : ℕ} (hn' : IsHighlyComposite n')
    (hnn' : n < n') :
    highlyCompositeCount (n : ℝ) + 1 ≤ highlyCompositeCount (n' : ℝ) := by
  rw [highlyCompositeCount_natCast, highlyCompositeCount_natCast]
  have hnot : n' ∉ (Finset.Icc 1 n).filter IsHighlyComposite := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.card_insert_of_notMem hnot]
  apply Finset.card_le_card
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn'.1, le_rfl⟩, hn'⟩
  · obtain ⟨hkI, hkHC⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_Icc] at hkI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkI.1, hkI.2.trans hnn'.le⟩, hkHC⟩

/-- At least `k + 1` highly composite numbers lie in `[1, 2 ^ k]`. -/
theorem add_one_le_highlyCompositeCount_two_pow (k : ℕ) :
    k + 1 ≤ highlyCompositeCount ((2 ^ k : ℕ) : ℝ) := by
  suffices h : ∃ n : ℕ, IsHighlyComposite n ∧ n ≤ 2 ^ k ∧ k + 1 ≤ highlyCompositeCount (n : ℝ) by
    obtain ⟨n, _, hn_le, hcount⟩ := h
    exact hcount.trans (highlyCompositeCount_mono (Nat.cast_le.mpr hn_le))
  induction k with
  | zero =>
    refine ⟨1, isHighlyComposite_one, le_rfl, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨n, hn, hn_le, hcount⟩ := ih
    obtain ⟨n', hn', hnn', hn'_le⟩ := exists_highlyComposite_Ioc_two_mul hn
    refine ⟨n', hn', ?_, ?_⟩
    · calc
        n' ≤ 2 * n := hn'_le
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hn_le
        _ = 2 ^ (k + 1) := by ring
    · have hstep := highlyCompositeCount_add_one_le_of_lt hn' hnn'
      omega

/-- Natural base-2 logarithm lower bound on `highlyCompositeCount`. -/
theorem nat_log_two_add_one_le_highlyCompositeCount {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 n + 1 ≤ highlyCompositeCount (n : ℝ) := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hn)
  exact (add_one_le_highlyCompositeCount_two_pow (Nat.log 2 n)).trans
    (highlyCompositeCount_mono (Nat.cast_le.mpr hpow))

/-- Real base-2 logarithm lower bound: `⌊Real.logb 2 x⌋₊ + 1 ≤ highlyCompositeCount x`
for all `1 ≤ x`. -/
theorem floor_logb_two_add_one_le_highlyCompositeCount {x : ℝ} (hx : 1 ≤ x) :
    ⌊Real.logb 2 x⌋₊ + 1 ≤ highlyCompositeCount x := by
  let k := ⌊Real.logb 2 x⌋₊
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogb_nonneg : 0 ≤ Real.logb 2 x := by
    rw [Real.logb]
    exact div_nonneg hlogx_nonneg hlog2_pos.le
  have hk_le : (k : ℝ) ≤ Real.log x / Real.log 2 := by
    simpa [k, Real.logb] using Nat.floor_le hlogb_nonneg
  have hk_mul : (k : ℝ) * Real.log 2 ≤ Real.log x :=
    (le_div_iff₀ hlog2_pos).mp hk_le
  have hpow_le : ((2 ^ k : ℕ) : ℝ) ≤ x := by
    have hexp : Real.exp ((k : ℝ) * Real.log 2) ≤ Real.exp (Real.log x) :=
      Real.exp_le_exp.mpr hk_mul
    rw [Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log (by linarith : 0 < x)] at hexp
    simpa using hexp
  exact (add_one_le_highlyCompositeCount_two_pow k).trans (highlyCompositeCount_mono hpow_le)

/-! ### 3. Factorization Product Formula, Prime-Swap Ratios & Exponent Monotonicity -/

/-- Product formula for the divisor-count function:
`σ 0 n = ∏ p ∈ n.primeFactors, (n.factorization p + 1)` for `n ≠ 0`. -/
theorem sigma_zero_eq_prod_factorization {n : ℕ} (hn : n ≠ 0) :
    σ 0 n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [sigma_zero_eq_card_divisors, Nat.card_divisors hn]

/-- Product formula for `σ 0 n` over any finite superset `S ⊇ n.primeFactors`. -/
theorem sigma_zero_eq_prod_of_primeFactors_subset {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) :
    σ 0 n = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [sigma_zero_eq_prod_factorization hn]
  refine Finset.prod_subset hS fun p _ hp => ?_
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  simp [hp]

/-- Exact divisor-count ratio identity when multiplying `n ≠ 0` by a prime power `p ^ a`. -/
theorem mul_sigma_zero_mul_prime_pow {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (a : ℕ) :
    (n.factorization p + 1) * σ 0 (n * p ^ a) = (n.factorization p + a + 1) * σ 0 n := by
  have hpa0 : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  have hnpa0 : n * p ^ a ≠ 0 := mul_ne_zero hn hpa0
  let S : Finset ℕ := insert p (n.primeFactors ∪ (n * p ^ a).primeFactors)
  have hpS : p ∈ S := Finset.mem_insert_self p _
  have hSn : n.primeFactors ⊆ S :=
    Finset.subset_union_left.trans (Finset.subset_insert p _)
  have hSm : (n * p ^ a).primeFactors ⊆ S :=
    Finset.subset_union_right.trans (Finset.subset_insert p _)
  rw [sigma_zero_eq_prod_of_primeFactors_subset hnpa0 hSm,
      sigma_zero_eq_prod_of_primeFactors_subset hn hSn,
      ← Finset.mul_prod_erase S _ hpS,
      ← Finset.mul_prod_erase S (fun r => n.factorization r + 1) hpS]
  have hfac_p : (n * p ^ a).factorization p = n.factorization p + a := by
    rw [Nat.factorization_mul hn hpa0, Finsupp.add_apply, hp.factorization_pow,
      Finsupp.single_eq_same]
  have hfac_erase :
      ∏ r ∈ S.erase p, ((n * p ^ a).factorization r + 1) =
        ∏ r ∈ S.erase p, (n.factorization r + 1) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
    rw [Nat.factorization_mul hn hpa0, Finsupp.add_apply, hp.factorization_pow]
    simp [hrp.symm]
  rw [hfac_p, hfac_erase]
  ring

theorem sigma_zero_mul_prime_pow_of_not_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hndvd : ¬ p ∣ n) (a : ℕ) :
    σ 0 (n * p ^ a) = (a + 1) * σ 0 n := by
  have h := mul_sigma_zero_mul_prime_pow hn hp a
  rw [Nat.factorization_eq_zero_of_not_dvd hndvd] at h
  simpa using h

theorem sigma_zero_mul_prime_of_not_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hndvd : ¬ p ∣ n) :
    σ 0 (n * p) = 2 * σ 0 n := by
  simpa using sigma_zero_mul_prime_pow_of_not_dvd hn hp hndvd 1

theorem two_mul_sigma_zero_mul_prime_of_factorization_eq_one {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (h1 : n.factorization p = 1) :
    2 * σ 0 (n * p) = 3 * σ 0 n := by
  have h := mul_sigma_zero_mul_prime_pow hn hp 1
  rw [h1, pow_one] at h
  simpa using h

/-- Exact divisor-count ratio identity when dividing `n ≠ 0` by a dividing prime power `p ^ a`
(where `a ≤ n.factorization p`). -/
theorem mul_sigma_zero_div_prime_pow {n p a : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (ha : a ≤ n.factorization p) :
    (n.factorization p + 1) * σ 0 (n / p ^ a) = (n.factorization p - a + 1) * σ 0 n := by
  have hdvd : p ^ a ∣ n := (hp.pow_dvd_iff_le_factorization hn).mpr ha
  have hm_mul : n / p ^ a * p ^ a = n := Nat.div_mul_cancel hdvd
  have hm0 : n / p ^ a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm_mul
    exact hn hm_mul.symm
  have hm_fac : (n / p ^ a).factorization p = n.factorization p - a := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, hp.factorization_pow,
      Finsupp.single_eq_same]
  have h := mul_sigma_zero_mul_prime_pow hm0 hp a
  rw [hm_mul, hm_fac, Nat.sub_add_cancel ha] at h
  exact h.symm

theorem mul_sigma_zero_div_prime {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n) :
    (n.factorization p + 1) * σ 0 (n / p) = n.factorization p * σ 0 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn).mp hdvd
    have h := mul_sigma_zero_div_prime_pow hn hp h1
    rw [pow_one, Nat.sub_add_cancel h1] at h
    exact h

theorem two_mul_sigma_zero_div_prime_of_factorization_eq_one {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (h1 : n.factorization p = 1) :
    2 * σ 0 (n / p) = σ 0 n := by
  have hdvd : p ∣ n := (hp.dvd_iff_one_le_factorization hn).mpr (by omega)
  have h := mul_sigma_zero_div_prime hp hdvd
  rw [h1] at h
  simpa using h

/-- **Single-Prime Swap Divisor Identity** (used in Erdős Lemma 1):
replacing `q ^ a` (`a ≤ n.factorization q`) by a fresh prime `P₁ ∤ n` yields
`(n.factorization q + 1) * σ 0 ((n / q ^ a) * P₁) = 2 * (n.factorization q - a + 1) * σ 0 n`. -/
theorem mul_sigma_zero_div_prime_pow_mul_prime {n q P₁ a : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hP₁ : P₁.Prime) (ha : a ≤ n.factorization q) (hndvd : ¬ P₁ ∣ n) :
    (n.factorization q + 1) * σ 0 ((n / q ^ a) * P₁) =
      2 * (n.factorization q - a + 1) * σ 0 n := by
  have hdvd : q ^ a ∣ n := (hq.pow_dvd_iff_le_factorization hn).mpr ha
  have hm_mul : n / q ^ a * q ^ a = n := Nat.div_mul_cancel hdvd
  have hm0 : n / q ^ a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm_mul
    exact hn hm_mul.symm
  have hndvd_m : ¬ P₁ ∣ (n / q ^ a) :=
    fun h => hndvd (dvd_of_mul_right_dvd (hm_mul ▸ mul_dvd_mul_right h (q ^ a)))
  rw [sigma_zero_mul_prime_of_not_dvd hm0 hP₁ hndvd_m]
  calc
    (n.factorization q + 1) * (2 * σ 0 (n / q ^ a))
        = 2 * ((n.factorization q + 1) * σ 0 (n / q ^ a)) := by ring
    _ = 2 * ((n.factorization q - a + 1) * σ 0 n) := by
        rw [mul_sigma_zero_div_prime_pow hn hq ha]
    _ = 2 * (n.factorization q - a + 1) * σ 0 n := by ring

/-- A product of distinct primes, each dividing `n`, divides `n`. -/
theorem prod_primes_dvd_of_forall_dvd {n : ℕ} {A : Finset ℕ}
    (hprime : ∀ q ∈ A, q.Prime) (hdvd : ∀ q ∈ A, q ∣ n) :
    (∏ q ∈ A, q) ∣ n := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert q₀ A hq₀ ih =>
    rw [Finset.prod_insert hq₀]
    have hq₀_prime : q₀.Prime := hprime q₀ (Finset.mem_insert_self q₀ A)
    have hA_dvd : (∏ q ∈ A, q) ∣ n :=
      ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
         (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime q₀ (∏ q ∈ A, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hprime q (Finset.mem_insert_of_mem hq)
      exact (Nat.coprime_primes hq₀_prime hq_prime).mpr fun heq => hq₀ (heq ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q₀ (Finset.mem_insert_self q₀ A)) hA_dvd

theorem factorization_prod_primes_eq_zero_of_notMem {r : ℕ} {A : Finset ℕ}
    (hprime : ∀ q ∈ A, q.Prime) (hr : r ∉ A) :
    (∏ q ∈ A, q).factorization r = 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert q₀ A hq₀ ih =>
    rw [Finset.prod_insert hq₀]
    have hq₀_prime : q₀.Prime := hprime q₀ (Finset.mem_insert_self q₀ A)
    have hprod0 : (∏ q ∈ A, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hprime q (Finset.mem_insert_of_mem hq)).ne_zero
    rw [Nat.factorization_mul hq₀_prime.ne_zero hprod0, Finsupp.add_apply]
    have hr0 : q₀ ≠ r := fun heq => hr (heq ▸ Finset.mem_insert_self q₀ A)
    have hrA : r ∉ A := fun hm => hr (Finset.mem_insert_of_mem hm)
    rw [hq₀_prime.factorization, ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq)) hrA]
    simp [hr0]

/-- **Multi-Prime Division Divisor Identity** (used in Erdős Lemmas 2–3 and Main Theorem):
for any `Finset` `A` of primes dividing `n ≠ 0`,
`(∏ q ∈ A, (n.factorization q + 1)) * σ 0 (n / ∏ q ∈ A, q) = (∏ q ∈ A, n.factorization q) * σ 0 n`. -/
theorem prod_mul_sigma_zero_div_prod_primes {n : ℕ} {A : Finset ℕ} (_hn : n ≠ 0)
    (hprime : ∀ q ∈ A, q.Prime) (hdvd : ∀ q ∈ A, q ∣ n) :
    (∏ q ∈ A, (n.factorization q + 1)) * σ 0 (n / ∏ q ∈ A, q) =
      (∏ q ∈ A, n.factorization q) * σ 0 n := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert q₀ A hq₀ ih =>
    have hA_prime : ∀ q ∈ A, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hA_dvd : ∀ q ∈ A, q ∣ n := fun q hq => hdvd q (Finset.mem_insert_of_mem hq)
    have hq₀_prime : q₀.Prime := hprime q₀ (Finset.mem_insert_self q₀ A)
    have hins_dvd : (∏ q ∈ insert q₀ A, q) ∣ n := prod_primes_dvd_of_forall_dvd hprime hdvd
    rw [Finset.prod_insert hq₀] at hins_dvd
    have hPA_dvd : (∏ q ∈ A, q) ∣ n := prod_primes_dvd_of_forall_dvd hA_prime hA_dvd
    have hdiv_eq : n / (∏ q ∈ insert q₀ A, q) = (n / ∏ q ∈ A, q) / q₀ := by
      rw [Finset.prod_insert hq₀, mul_comm, Nat.div_div_eq_div_mul]
    have hq₀_dvd_div : q₀ ∣ (n / ∏ q ∈ A, q) := by
      rcases hins_dvd with ⟨k, hk⟩
      have hPA0 : (∏ q ∈ A, q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq => (hA_prime q hq).ne_zero
      refine ⟨k, ?_⟩
      have hmul : q₀ * (∏ q ∈ A, q) * k = (∏ q ∈ A, q) * (q₀ * k) := by ring
      rw [hk, hmul, Nat.mul_div_right _ (Nat.pos_of_ne_zero hPA0)]
    have hfac_q₀ : (n / ∏ q ∈ A, q).factorization q₀ = n.factorization q₀ := by
      rw [Nat.factorization_div hPA_dvd, Finsupp.tsub_apply,
        factorization_prod_primes_eq_zero_of_notMem hA_prime hq₀, Nat.sub_zero]
    rw [hdiv_eq, Finset.prod_insert hq₀, Finset.prod_insert hq₀]
    have hstep := mul_sigma_zero_div_prime hq₀_prime hq₀_dvd_div
    rw [hfac_q₀] at hstep
    calc
      ((n.factorization q₀ + 1) * ∏ q ∈ A, (n.factorization q + 1)) *
          σ 0 ((n / ∏ q ∈ A, q) / q₀)
          = (∏ q ∈ A, (n.factorization q + 1)) *
              ((n.factorization q₀ + 1) * σ 0 ((n / ∏ q ∈ A, q) / q₀)) := by ring
      _ = (∏ q ∈ A, (n.factorization q + 1)) *
            (n.factorization q₀ * σ 0 (n / ∏ q ∈ A, q)) := by rw [hstep]
      _ = n.factorization q₀ *
            ((∏ q ∈ A, (n.factorization q + 1)) * σ 0 (n / ∏ q ∈ A, q)) := by ring
      _ = n.factorization q₀ * ((∏ q ∈ A, n.factorization q) * σ 0 n) := by
            rw [ih hA_prime hA_dvd]
      _ = (n.factorization q₀ * ∏ q ∈ A, n.factorization q) * σ 0 n := by ring

/-- **Multi-Prime Multiplication Divisor Identity** (used in Erdős Lemmas 2–3 and Main Theorem):
for any `Finset` `B` of primes and `m ≠ 0`,
`(∏ p ∈ B, (m.factorization p + 1)) * σ 0 (m * ∏ p ∈ B, p) = (∏ p ∈ B, (m.factorization p + 2)) * σ 0 m`. -/
theorem prod_mul_sigma_zero_mul_prod_primes {m : ℕ} {B : Finset ℕ} (hm : m ≠ 0)
    (hprime : ∀ p ∈ B, p.Prime) :
    (∏ p ∈ B, (m.factorization p + 1)) * σ 0 (m * ∏ p ∈ B, p) =
      (∏ p ∈ B, (m.factorization p + 2)) * σ 0 m := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p₀ B hp₀ ih =>
    have hB_prime : ∀ p ∈ B, p.Prime := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
    have hp₀_prime : p₀.Prime := hprime p₀ (Finset.mem_insert_self p₀ B)
    have hPB0 : (∏ p ∈ B, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hB_prime p hp).ne_zero
    have hmPB0 : m * (∏ p ∈ B, p) ≠ 0 := mul_ne_zero hm hPB0
    have hfac_p₀ : (m * ∏ p ∈ B, p).factorization p₀ = m.factorization p₀ := by
      rw [Nat.factorization_mul hm hPB0, Finsupp.add_apply,
        factorization_prod_primes_eq_zero_of_notMem hB_prime hp₀, add_zero]
    have hmul_eq : m * (∏ p ∈ insert p₀ B, p) = (m * ∏ p ∈ B, p) * p₀ ^ 1 := by
      rw [Finset.prod_insert hp₀, pow_one]
      ring
    have hstep := mul_sigma_zero_mul_prime_pow hmPB0 hp₀_prime 1
    rw [hfac_p₀] at hstep
    rw [hmul_eq, Finset.prod_insert hp₀, Finset.prod_insert hp₀]
    calc
      ((m.factorization p₀ + 1) * ∏ p ∈ B, (m.factorization p + 1)) *
          σ 0 ((m * ∏ p ∈ B, p) * p₀ ^ 1)
          = (∏ p ∈ B, (m.factorization p + 1)) *
              ((m.factorization p₀ + 1) * σ 0 ((m * ∏ p ∈ B, p) * p₀ ^ 1)) := by ring
      _ = (∏ p ∈ B, (m.factorization p + 1)) *
            ((m.factorization p₀ + 2) * σ 0 (m * ∏ p ∈ B, p)) := by rw [hstep]
      _ = (m.factorization p₀ + 2) *
            ((∏ p ∈ B, (m.factorization p + 1)) * σ 0 (m * ∏ p ∈ B, p)) := by ring
      _ = (m.factorization p₀ + 2) * ((∏ p ∈ B, (m.factorization p + 2)) * σ 0 m) := by
            rw [ih hB_prime]
      _ = ((m.factorization p₀ + 2) * ∏ p ∈ B, (m.factorization p + 2)) * σ 0 m := by ring

theorem sigma_zero_mul_prod_primes_of_forall_not_dvd {m : ℕ} {B : Finset ℕ} (hm : m ≠ 0)
    (hprime : ∀ p ∈ B, p.Prime) (hndvd : ∀ p ∈ B, ¬ p ∣ m) :
    σ 0 (m * ∏ p ∈ B, p) = 2 ^ B.card * σ 0 m := by
  have h := prod_mul_sigma_zero_mul_prod_primes hm hprime
  have h1 : ∏ p ∈ B, (m.factorization p + 1) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    simp [Nat.factorization_eq_zero_of_not_dvd (hndvd p hp)]
  have h2 : ∏ p ∈ B, (m.factorization p + 2) = 2 ^ B.card := by
    calc
      ∏ p ∈ B, (m.factorization p + 2) = ∏ _p ∈ B, 2 := by
        refine Finset.prod_congr rfl fun p hp => ?_
        simp [Nat.factorization_eq_zero_of_not_dvd (hndvd p hp)]
      _ = 2 ^ B.card := Finset.prod_const 2
  rw [h1, h2, one_mul] at h
  exact h

theorem two_pow_mul_sigma_zero_mul_prod_primes_of_forall_eq_one {m : ℕ} {B : Finset ℕ}
    (hm : m ≠ 0) (hprime : ∀ p ∈ B, p.Prime) (hone : ∀ p ∈ B, m.factorization p = 1) :
    2 ^ B.card * σ 0 (m * ∏ p ∈ B, p) = 3 ^ B.card * σ 0 m := by
  have h := prod_mul_sigma_zero_mul_prod_primes hm hprime
  have h2 : ∏ p ∈ B, (m.factorization p + 1) = 2 ^ B.card := by
    calc
      ∏ p ∈ B, (m.factorization p + 1) = ∏ _p ∈ B, 2 :=
        Finset.prod_congr rfl fun p hp => by rw [hone p hp]
      _ = 2 ^ B.card := Finset.prod_const 2
  have h3 : ∏ p ∈ B, (m.factorization p + 2) = 3 ^ B.card := by
    calc
      ∏ p ∈ B, (m.factorization p + 2) = ∏ _p ∈ B, 3 :=
        Finset.prod_congr rfl fun p hp => by rw [hone p hp]
      _ = 3 ^ B.card := Finset.prod_const 3
  rw [h2, h3] at h
  exact h

theorem two_pow_mul_sigma_zero_div_prod_primes_of_forall_eq_one {n : ℕ} {A : Finset ℕ}
    (hn : n ≠ 0) (hprime : ∀ q ∈ A, q.Prime) (hone : ∀ q ∈ A, n.factorization q = 1) :
    2 ^ A.card * σ 0 (n / ∏ q ∈ A, q) = σ 0 n := by
  have hdvd : ∀ q ∈ A, q ∣ n := fun q hq =>
    ((hprime q hq).dvd_iff_one_le_factorization hn).mpr (by rw [hone q hq])
  have h := prod_mul_sigma_zero_div_prod_primes hn hprime hdvd
  have h2 : ∏ q ∈ A, (n.factorization q + 1) = 2 ^ A.card := by
    calc
      ∏ q ∈ A, (n.factorization q + 1) = ∏ _q ∈ A, 2 :=
        Finset.prod_congr rfl fun q hq => by rw [hone q hq]
      _ = 2 ^ A.card := Finset.prod_const 2
  have h1 : ∏ q ∈ A, n.factorization q = 1 :=
    Finset.prod_eq_one fun q hq => hone q hq
  rw [h2, h1, one_mul] at h
  exact h

/-- **Ramanujan–Erdős Prime-Exponent Monotonicity**:
for any highly composite number `n` and primes `p < q`, `n.factorization q ≤ n.factorization p`. -/
theorem factorization_anti_of_isHighlyComposite {n p q : ℕ} (hn : IsHighlyComposite n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    n.factorization q ≤ n.factorization p := by
  by_contra hlt
  replace hlt : n.factorization p < n.factorization q := Nat.lt_of_not_ge hlt
  set a := n.factorization p
  set b := n.factorization q
  set d := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hd_le : d ≤ n.factorization q := Nat.sub_le b a
  have hdvd : q ^ d ∣ n := (hq.pow_dvd_iff_le_factorization hn.ne_zero).mpr hd_le
  let m := (n / q ^ d) * p ^ d
  have hdiv_mul : (n / q ^ d) * q ^ d = n := Nat.div_mul_cancel hdvd
  have hdiv_pos : 0 < n / q ^ d :=
    Nat.div_pos (Nat.le_of_dvd hn.1 hdvd) (pow_pos hq.pos d)
  have hm_pos : 0 < m := mul_pos hdiv_pos (pow_pos hp.pos d)
  have hm1 : 1 ≤ m := hm_pos
  have hmn : m < n := by
    have hpow_lt : p ^ d < q ^ d := Nat.pow_lt_pow_left hpq hd_pos.ne'
    calc
      m = (n / q ^ d) * p ^ d := rfl
      _ < (n / q ^ d) * q ^ d := Nat.mul_lt_mul_of_pos_left hpow_lt hdiv_pos
      _ = n := hdiv_mul
  have hσ_eq : σ 0 m = σ 0 n := by
    have hm0 : m ≠ 0 := hm_pos.ne'
    have hdiv0 : n / q ^ d ≠ 0 := hdiv_pos.ne'
    have hpd0 : p ^ d ≠ 0 := (pow_pos hp.pos d).ne'
    have hm_fac : ∀ r, m.factorization r =
        n.factorization r - (q ^ d).factorization r + (p ^ d).factorization r := fun r => by
      simp only [m, Nat.factorization_mul hdiv0 hpd0, Nat.factorization_div hdvd,
        Finsupp.add_apply, Finsupp.tsub_apply]
    have hm_p : m.factorization p = b := by
      rw [hm_fac p, hq.factorization_pow, hp.factorization_pow]
      simp only [Finsupp.single_apply, hpq.ne', ↓reduceIte]
      omega
    have hm_q : m.factorization q = a := by
      rw [hm_fac q, hq.factorization_pow, hp.factorization_pow]
      simp only [Finsupp.single_apply, hpq.ne, ↓reduceIte]
      omega
    have hm_other : ∀ r, r ≠ p → r ≠ q → m.factorization r = n.factorization r := by
      intro r hrp hrq
      rw [hm_fac r, hq.factorization_pow, hp.factorization_pow]
      simp only [Finsupp.single_apply, hrq.symm, hrp.symm, ↓reduceIte]
      omega
    let S : Finset ℕ := insert p (insert q (n.primeFactors ∪ m.primeFactors))
    have hSn : n.primeFactors ⊆ S :=
      Finset.subset_union_left.trans
        ((Finset.subset_insert q _).trans (Finset.subset_insert p _))
    have hSm : m.primeFactors ⊆ S :=
      Finset.subset_union_right.trans
        ((Finset.subset_insert q _).trans (Finset.subset_insert p _))
    have hpS : p ∈ S := Finset.mem_insert_self p _
    have hqS_erase : q ∈ S.erase p :=
      Finset.mem_erase.mpr ⟨hpq.ne', Finset.mem_insert_of_mem (Finset.mem_insert_self q _)⟩
    rw [sigma_zero_eq_prod_of_primeFactors_subset hm0 hSm,
        sigma_zero_eq_prod_of_primeFactors_subset hn.ne_zero hSn,
        ← Finset.mul_prod_erase S _ hpS,
        ← Finset.mul_prod_erase (S.erase p) _ hqS_erase,
        ← Finset.mul_prod_erase S (fun r => n.factorization r + 1) hpS,
        ← Finset.mul_prod_erase (S.erase p) (fun r => n.factorization r + 1) hqS_erase]
    have hrest :
        ∏ r ∈ (S.erase p).erase q, (m.factorization r + 1) =
          ∏ r ∈ (S.erase p).erase q, (n.factorization r + 1) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
      have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      rw [hm_other r hrp hrq]
    rw [hm_p, hm_q, hrest]
    change (b + 1) * ((a + 1) * _) = (a + 1) * ((b + 1) * _)
    ring
  exact (hn.2 m hm1 hmn).ne hσ_eq

/-- Weak inequality form of prime-exponent monotonicity for `p ≤ q`. -/
theorem factorization_anti_le_of_isHighlyComposite {n p q : ℕ} (hn : IsHighlyComposite n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    n.factorization q ≤ n.factorization p := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · exact factorization_anti_of_isHighlyComposite hn hp hq hlt

theorem one_le_factorization_of_prime_le_of_dvd {n p q : ℕ} (hn : IsHighlyComposite n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (hqn : q ∣ n) :
    1 ≤ n.factorization p := by
  have h1 : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn.ne_zero).mp hqn
  exact h1.trans (factorization_anti_le_of_isHighlyComposite hn hp hq hpq)

theorem prime_dvd_of_prime_le_of_dvd {n p q : ℕ} (hn : IsHighlyComposite n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (hqn : q ∣ n) :
    p ∣ n :=
  (hp.dvd_iff_one_le_factorization hn.ne_zero).mpr
    (one_le_factorization_of_prime_le_of_dvd hn hp hq hpq hqn)

/-- **Consecutive Prime Support** (exponent form): if `n` is highly composite, every prime
`p ≤ n.maxPrimeFac` satisfies `1 ≤ n.factorization p`. -/
theorem one_le_factorization_of_le_maxPrimeFac {n p : ℕ} (hn : IsHighlyComposite n)
    (hp : p.Prime) (hpP : p ≤ n.maxPrimeFac) :
    1 ≤ n.factorization p := by
  have h1n : 1 < n := Nat.one_lt_maxPrimeFac_iff.mp (hp.one_lt.trans_le hpP)
  exact one_le_factorization_of_prime_le_of_dvd hn hp
    (Nat.prime_maxPrimeFac_of_one_lt h1n) hpP Nat.maxPrimeFac_dvd

/-- **Consecutive Prime Support** (divisibility form): if `n` is highly composite, every prime
`p ≤ n.maxPrimeFac` divides `n`. -/
theorem prime_dvd_of_le_maxPrimeFac {n p : ℕ} (hn : IsHighlyComposite n)
    (hp : p.Prime) (hpP : p ≤ n.maxPrimeFac) :
    p ∣ n :=
  (hp.dvd_iff_one_le_factorization hn.ne_zero).mpr
    (one_le_factorization_of_le_maxPrimeFac hn hp hpP)

/-- A prime divides a highly composite number `n` if and only if `p ≤ n.maxPrimeFac`. -/
theorem prime_dvd_iff_le_maxPrimeFac {n p : ℕ} (hn : IsHighlyComposite n) (hp : p.Prime) :
    p ∣ n ↔ p ≤ n.maxPrimeFac :=
  ⟨Nat.le_maxPrimeFac hn.ne_zero hp, prime_dvd_of_le_maxPrimeFac hn hp⟩

/-- Every highly composite number `n > 1` is even. -/
theorem even_of_isHighlyComposite_of_one_lt {n : ℕ} (hn : IsHighlyComposite n) (h1n : 1 < n) :
    Even n := by
  rw [even_iff_two_dvd]
  exact prime_dvd_of_le_maxPrimeFac hn Nat.prime_two
    (Nat.prime_maxPrimeFac_of_one_lt h1n).two_le

/-- The prime support of any highly composite number `n` is precisely the set of all primes
up to `n.maxPrimeFac`. -/
theorem primeFactors_eq_primesLE_maxPrimeFac {n : ℕ} (hn : IsHighlyComposite n) :
    n.primeFactors = Nat.primesLE n.maxPrimeFac := by
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primesLE]
  refine ⟨fun ⟨hp, hpdvd, _⟩ => ⟨Nat.le_maxPrimeFac hn.ne_zero hp hpdvd, hp⟩,
    fun ⟨hpP, hp⟩ => ⟨hp, prime_dvd_of_le_maxPrimeFac hn hp hpP, hn.ne_zero⟩⟩

/-- The number of distinct prime factors of a highly composite `n` equals `π(n.maxPrimeFac)`. -/
theorem card_primeFactors_eq_primeCounting_maxPrimeFac {n : ℕ} (hn : IsHighlyComposite n) :
    n.primeFactors.card = Nat.primeCounting n.maxPrimeFac := by
  rw [primeFactors_eq_primesLE_maxPrimeFac hn, Nat.primesLE_card_eq_primeCounting]

/-- For every highly composite number `n`, `primorial n.maxPrimeFac` divides `n`. -/
theorem primorial_maxPrimeFac_dvd {n : ℕ} (hn : IsHighlyComposite n) :
    primorial n.maxPrimeFac ∣ n := by
  rw [primorial_eq_prod_primesLE]
  refine prod_primes_dvd_of_forall_dvd (fun p hp => Nat.prime_of_mem_primesLE hp) fun p hp => ?_
  exact prime_dvd_of_le_maxPrimeFac hn (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp)

/-- **Primorial Lower Bound**: for every highly composite number `n`,
`primorial n.maxPrimeFac ≤ n`. -/
theorem primorial_maxPrimeFac_le {n : ℕ} (hn : IsHighlyComposite n) :
    primorial n.maxPrimeFac ≤ n :=
  Nat.le_of_dvd hn.1 (primorial_maxPrimeFac_dvd hn)

/-! ### 4. Erdős (1944) Lemma 1 via Bertrand's Postulate & Chebyshev Bounds -/

/-- **Sharp Bertrand Prime-Power Ceiling**: for any highly composite `n > 1` with largest prime
factor `P = n.maxPrimeFac` and any prime `q`, `q ^ (n.factorization q) ≤ (2 * P - 1) ^ 2`.
(If `q ^ ⌈κ/2⌉ ≥ 2 * P`, swapping `q ^ ⌈κ/2⌉` for a Bertrand prime `P₁ ∈ (P, 2 * P)` yields
`n₁ < n` with `σ 0 n₁ ≥ σ 0 n`.) -/
theorem pow_factorization_le_two_mul_maxPrimeFac_sub_one_sq {n q : ℕ}
    (hn : IsHighlyComposite n) (h1n : 1 < n) (hq : q.Prime) :
    q ^ n.factorization q ≤ (2 * n.maxPrimeFac - 1) ^ 2 := by
  set P := n.maxPrimeFac
  set κ := n.factorization q
  have hP_prime : P.Prime := Nat.prime_maxPrimeFac_of_one_lt h1n
  have hP2 : 2 ≤ P := hP_prime.two_le
  rcases eq_or_ne κ 0 with hκ0 | hκ0
  · rw [hκ0, pow_zero]
    exact Nat.one_le_pow 2 (2 * P - 1) (by omega)
  · let a := (κ + 1) / 2
    have ha_le : a ≤ κ := by omega
    have h2a_le : 2 * a ≤ κ + 1 := by omega
    have hκ_le : κ ≤ 2 * a := by omega
    have hqa_lt : q ^ a < 2 * P := by
      by_contra hge
      replace hge : 2 * P ≤ q ^ a := Nat.le_of_not_lt hge
      obtain ⟨P₁, hP₁, hPP₁, hP₁_le⟩ := Nat.exists_prime_lt_and_le_two_mul P (by omega)
      have hP₁_ne : P₁ ≠ 2 * P := by
        intro heq
        have hdvd2 : 2 ∣ P₁ := ⟨P, heq⟩
        rcases (Nat.dvd_prime hP₁).mp hdvd2 with h21 | h2P₁ <;> omega
      have hP₁_lt : P₁ < q ^ a := (lt_of_le_of_ne hP₁_le hP₁_ne).trans_le hge
      have hndvd_P₁ : ¬ P₁ ∣ n := fun h => (Nat.le_maxPrimeFac hn.ne_zero hP₁ h).not_gt hPP₁
      have hdvd_qa : q ^ a ∣ n := (hq.pow_dvd_iff_le_factorization hn.ne_zero).mpr ha_le
      let n₁ := (n / q ^ a) * P₁
      have hdiv_pos : 0 < n / q ^ a :=
        Nat.div_pos (Nat.le_of_dvd hn.1 hdvd_qa) (pow_pos hq.pos a)
      have hn₁_one : 1 ≤ n₁ := mul_pos hdiv_pos hP₁.pos
      have hn₁_lt : n₁ < n := by
        calc
          n₁ = (n / q ^ a) * P₁ := rfl
          _ < (n / q ^ a) * q ^ a := Nat.mul_lt_mul_of_pos_left hP₁_lt hdiv_pos
          _ = n := Nat.div_mul_cancel hdvd_qa
      have hswap := mul_sigma_zero_div_prime_pow_mul_prime hn.ne_zero hq hP₁ ha_le hndvd_P₁
      have hcoef : κ + 1 ≤ 2 * (κ - a + 1) := by omega
      have hσ_mul : (κ + 1) * σ 0 n ≤ (κ + 1) * σ 0 n₁ := by
        rw [hswap]
        exact Nat.mul_le_mul_right (σ 0 n) hcoef
      have hσ_le : σ 0 n ≤ σ 0 n₁ := Nat.le_of_mul_le_mul_left hσ_mul (by omega)
      exact (hn.2 n₁ hn₁_one hn₁_lt).not_ge hσ_le
    have hqa_le : q ^ a ≤ 2 * P - 1 := by omega
    calc
      q ^ κ ≤ q ^ (2 * a) := Nat.pow_le_pow_right hq.pos hκ_le
      _ = (q ^ a) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ (2 * P - 1) ^ 2 := Nat.pow_le_pow_left hqa_le 2

theorem pow_factorization_lt_two_mul_maxPrimeFac_sq {n q : ℕ}
    (hn : IsHighlyComposite n) (h1n : 1 < n) (hq : q.Prime) :
    q ^ n.factorization q < (2 * n.maxPrimeFac) ^ 2 := by
  have hP2 : 2 ≤ n.maxPrimeFac := (Nat.prime_maxPrimeFac_of_one_lt h1n).two_le
  refine (pow_factorization_le_two_mul_maxPrimeFac_sub_one_sq hn h1n hq).trans_lt ?_
  exact Nat.pow_lt_pow_left (by omega : 2 * n.maxPrimeFac - 1 < 2 * n.maxPrimeFac) (by decide)

theorem pow_factorization_lt_maxPrime_pow_four {n q : ℕ}
    (hn : IsHighlyComposite n) (h1n : 1 < n) (hq : q.Prime) :
    q ^ n.factorization q < n.maxPrimeFac ^ 4 := by
  have hP2 : 2 ≤ n.maxPrimeFac := (Nat.prime_maxPrimeFac_of_one_lt h1n).two_le
  refine (pow_factorization_lt_two_mul_maxPrimeFac_sq hn h1n hq).trans_le ?_
  have h4 : 4 ≤ n.maxPrimeFac ^ 2 := by nlinarith
  nlinarith

/-- **Erdős (1944) Prime-Power Ceiling (`q ^ κ_q < P ^ 6`)**: valid for all highly composite `n > 1`
and every prime `q`. -/
theorem pow_factorization_lt_maxPrime_pow {n q : ℕ}
    (hn : IsHighlyComposite n) (h1n : 1 < n) (hq : q.Prime) :
    q ^ n.factorization q < n.maxPrimeFac ^ 6 := by
  have hP1 : 1 ≤ n.maxPrimeFac := (Nat.prime_maxPrimeFac_of_one_lt h1n).one_le
  exact (pow_factorization_lt_maxPrime_pow_four hn h1n hq).trans_le
    (Nat.pow_le_pow_right hP1 (by decide))

theorem pow_factorization_lt_two_mul_maxPrime_pow_six {n q : ℕ}
    (hn : IsHighlyComposite n) (h1n : 1 < n) (hq : q.Prime) :
    q ^ n.factorization q < (2 * n.maxPrimeFac) ^ 6 :=
  (pow_factorization_lt_maxPrime_pow hn h1n hq).trans_le
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ two_pos) 6)

/-- Upper bound `n ≤ P ^ (4 * π(P))` for every highly composite `n > 1` with `P = n.maxPrimeFac`. -/
theorem le_maxPrimeFac_pow_four_mul_primeCounting {n : ℕ}
    (hn : IsHighlyComposite n) (h1n : 1 < n) :
    n ≤ n.maxPrimeFac ^ (4 * Nat.primeCounting n.maxPrimeFac) := by
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
        Nat.prod_primeFactors_pow_factorization hn.ne_zero
    _ ≤ ∏ _q ∈ n.primeFactors, n.maxPrimeFac ^ 4 := by
        refine Finset.prod_le_prod fun q hq => ?_
        exact (pow_factorization_lt_maxPrime_pow_four hn h1n
          (Nat.prime_of_mem_primeFactors hq)).le
    _ = (n.maxPrimeFac ^ 4) ^ n.primeFactors.card := Finset.prod_const _
    _ = n.maxPrimeFac ^ (4 * Nat.primeCounting n.maxPrimeFac) := by
        rw [← pow_mul, card_primeFactors_eq_primeCounting_maxPrimeFac hn]

/-- Erdős's (1944, p. 132) strict bound `n < P ^ (6 * π(P))` for every highly composite `n > 1`. -/
theorem lt_maxPrimeFac_pow_six_mul_primeCounting {n : ℕ}
    (hn : IsHighlyComposite n) (h1n : 1 < n) :
    n < n.maxPrimeFac ^ (6 * Nat.primeCounting n.maxPrimeFac) := by
  have hP2 : 2 ≤ n.maxPrimeFac := (Nat.prime_maxPrimeFac_of_one_lt h1n).two_le
  have hπ_pos : 0 < Nat.primeCounting n.maxPrimeFac := by
    rw [← card_primeFactors_eq_primeCounting_maxPrimeFac hn, Finset.card_pos]
    exact ⟨n.maxPrimeFac,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_maxPrimeFac_of_one_lt h1n, Nat.maxPrimeFac_dvd, hn.ne_zero⟩⟩
  refine (le_maxPrimeFac_pow_four_mul_primeCounting hn h1n).trans_lt ?_
  exact Nat.pow_lt_pow_right (by omega) (by omega)

private theorem half_le_log_two_le_one : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hexp_mul : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith
    have hlog := Real.log_le_log hexp_pos hexp_le
    rwa [Real.log_exp] at hlog
  · linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]

/-- **Erdős (1944) Lemma 1 — Explicit Global Lower Bound on `maxPrimeFac`**:
for *every* highly composite integer `n`, `(1 / 24 : ℝ) * Real.log n ≤ n.maxPrimeFac`. -/
theorem div_twenty_four_mul_log_le_maxPrimeFac {n : ℕ} (hn : IsHighlyComposite n) :
    (1 / 24 : ℝ) * Real.log n ≤ (n.maxPrimeFac : ℝ) := by
  rcases eq_or_lt_of_le hn.1 with h1 | h1n
  · subst h1
    simp
  · set P := n.maxPrimeFac
    have hP2 : 2 ≤ P := (Nat.prime_maxPrimeFac_of_one_lt h1n).two_le
    have hPR2 : (2 : ℝ) ≤ (P : ℝ) := Nat.ofNat_le_cast.mpr hP2
    have hPR_pos : (0 : ℝ) < (P : ℝ) := by linarith
    have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hPR_pos
    have hsqrt_gt1 : 1 < Real.sqrt P := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hlog_sqrt_pos : 0 < Real.log (Real.sqrt P) := Real.log_pos hsqrt_gt1
    have hlog_sqrt_eq : Real.log (Real.sqrt P) = (1 / 2 : ℝ) * Real.log P := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hPR_pos]
    have hlog_sqrt_le : Real.log (Real.sqrt P) ≤ Real.sqrt P := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hlogP_le_sqrt : Real.log P ≤ 2 * Real.sqrt P := by linarith
    have hpi := Chebyshev.pi_le_log4_mul_div (x := (P : ℝ)) (by linarith)
    rw [Nat.floor_natCast] at hpi
    have hpi_mul : (Nat.primeCounting P : ℝ) * Real.log (Real.sqrt P) ≤
        Real.log 4 * P + Real.sqrt P * Real.log (Real.sqrt P) := by
      have hm := mul_le_mul_of_nonneg_right hpi hlog_sqrt_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hlog_sqrt_pos.ne'] at hm
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith [half_le_log_two_le_one.2]
    have hsqrt_sq : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hPR_pos.le
    have hpi_logP : (Nat.primeCounting P : ℝ) * Real.log P ≤ 6 * (P : ℝ) := by
      have h1 : (Nat.primeCounting P : ℝ) * Real.log P =
          2 * ((Nat.primeCounting P : ℝ) * Real.log (Real.sqrt P)) := by
        rw [hlog_sqrt_eq]
        ring
      have h2 : 2 * (Real.sqrt P * Real.log (Real.sqrt P)) ≤ 2 * (P : ℝ) := by
        nlinarith [hsqrt_pos, hlog_sqrt_le, hsqrt_sq]
      nlinarith
    have hn_le := le_maxPrimeFac_pow_four_mul_primeCounting hn h1n
    have hlog_n : Real.log n ≤ 4 * ((Nat.primeCounting P : ℝ) * Real.log P) := by
      have hcast : (n : ℝ) ≤ ((P ^ (4 * Nat.primeCounting P) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hn_le
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hn.pos) hcast
      rw [Nat.cast_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    linarith

/-- Chebyshev's `θ(n.maxPrimeFac) ≤ log n` for every highly composite `n`. -/
theorem theta_maxPrimeFac_le_log {n : ℕ} (hn : IsHighlyComposite n) :
    Chebyshev.theta n.maxPrimeFac ≤ Real.log n := by
  have hθ : Chebyshev.theta (n.maxPrimeFac : ℝ) = Real.log (primorial n.maxPrimeFac) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  rw [hθ]
  exact Real.log_le_log (Nat.cast_pos.mpr (primorial_pos _))
    (Nat.cast_le.mpr (primorial_maxPrimeFac_le hn))

/-- **Erdős (1944) Lemma 1 — Explicit Chebyshev Upper Bound on `maxPrimeFac`**:
whenever `n` is highly composite with `52 ^ 4 ≤ n.maxPrimeFac`,
`(n.maxPrimeFac : ℝ) ≤ 4 * Real.log n`. -/
theorem maxPrimeFac_le_four_mul_log_of_ge {n : ℕ} (hn : IsHighlyComposite n)
    (hP : 52 ^ 4 ≤ n.maxPrimeFac) :
    (n.maxPrimeFac : ℝ) ≤ 4 * Real.log n := by
  set P := n.maxPrimeFac
  have hPR : (52 ^ 4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPR1 : (1 : ℝ) ≤ (P : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hPR_pos : (0 : ℝ) < (P : ℝ) := by linarith
  set s := Real.sqrt (P : ℝ)
  set u := Real.sqrt s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hPR_pos
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hs_pos
  have hu_sq : u ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hs_sq : s ^ 2 = (P : ℝ) := Real.sq_sqrt hPR_pos.le
  have hu4 : u ^ 4 = (P : ℝ) := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [hu_sq]
      _ = (P : ℝ) := hs_sq
  have hu52 : (52 : ℝ) ≤ u := by
    by_contra hlt
    have hpow : u ^ 4 < (52 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ (lt_of_not_ge hlt) hu_pos.le (by decide)
    linarith
  have hlogP : Real.log P ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    push_cast
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hlogP1 : Real.log ((P : ℝ) + 1) ≤ 5 * u ^ 3 := by
    have hP1_le : (P : ℝ) + 1 ≤ 2 * (P : ℝ) := by linarith
    have h1 : Real.log ((P : ℝ) + 1) ≤ Real.log (2 * (P : ℝ)) :=
      Real.log_le_log (by positivity) hP1_le
    rw [Real.log_mul two_ne_zero hPR_pos.ne'] at h1
    have hlog2 := half_le_log_two_le_one.2
    have hu_le_u3 : u ≤ u ^ 3 := by nlinarith
    have h1_le_u3 : (1 : ℝ) ≤ u ^ 3 := by nlinarith
    linarith
  have h2sqrt_log : 2 * s * Real.log P ≤ 8 * u ^ 3 := by
    rw [← hu_sq]
    have hlogP_nn : 0 ≤ Real.log P := Real.log_nonneg hPR1
    nlinarith
  have hcheb := Chebyshev.theta_ge P
  have hlog_n := theta_maxPrimeFac_le_log hn
  have hlog2_lb := half_le_log_two_le_one.1
  have hP_log2 : (1 / 2 : ℝ) * (P : ℝ) ≤ (P : ℝ) * Real.log 2 := by nlinarith
  have herr : 13 * u ^ 3 ≤ (1 / 4 : ℝ) * (P : ℝ) := by
    rw [← hu4]
    nlinarith
  linarith

/-- **Erdős (1944) Lemma 1 — Eventual Form**:
for all sufficiently large `n`, if `n` is highly composite then
`(1 / 24 : ℝ) * Real.log n ≤ n.maxPrimeFac ≤ 4 * Real.log n`. -/
theorem eventually_maxPrimeFac_log_bounds :
    ∀ᶠ n : ℕ in atTop, IsHighlyComposite n →
      (1 / 24 : ℝ) * Real.log n ≤ (n.maxPrimeFac : ℝ) ∧
        (n.maxPrimeFac : ℝ) ≤ 4 * Real.log n := by
  let N₀ : ℕ := ⌈Real.exp (24 * ((52 ^ 4 : ℕ) : ℝ))⌉₊ + 1
  filter_upwards [eventually_ge_atTop N₀] with n hnN₀ hn
  refine ⟨div_twenty_four_mul_log_le_maxPrimeFac hn, ?_⟩
  apply maxPrimeFac_le_four_mul_log_of_ge hn
  have hexp_le : Real.exp (24 * ((52 ^ 4 : ℕ) : ℝ)) ≤ (n : ℝ) := by
    have h1 : Real.exp (24 * ((52 ^ 4 : ℕ) : ℝ)) ≤ (⌈Real.exp (24 * ((52 ^ 4 : ℕ) : ℝ))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈Real.exp (24 * ((52 ^ 4 : ℕ) : ℝ))⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans hnN₀
    linarith
  have hlog_ge : 24 * ((52 ^ 4 : ℕ) : ℝ) ≤ Real.log n := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hlb := div_twenty_four_mul_log_le_maxPrimeFac hn
  have hP_ge : ((52 ^ 4 : ℕ) : ℝ) ≤ (n.maxPrimeFac : ℝ) := by linarith
  exact Nat.cast_le.mp hP_ge

/-- **Erdős (1944) Lemma 1 — Global Uniform Form for all `n > 1`**:
there exist absolute constants `c₁, c₂ > 0` such that every highly composite `n > 1` satisfies
`c₁ * Real.log n ≤ n.maxPrimeFac ≤ c₂ * Real.log n`. -/
theorem exists_pos_constants_maxPrimeFac_log_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, IsHighlyComposite n → 1 < n →
        c₁ * Real.log n ≤ (n.maxPrimeFac : ℝ) ∧
          (n.maxPrimeFac : ℝ) ≤ c₂ * Real.log n := by
  refine ⟨1 / 24, 2 * (52 ^ 4 : ℝ), by norm_num, by norm_num, fun n hn h1n => ?_⟩
  refine ⟨div_twenty_four_mul_log_le_maxPrimeFac hn, ?_⟩
  rcases le_or_gt (52 ^ 4) n.maxPrimeFac with hP | hP
  · have h4 := maxPrimeFac_le_four_mul_log_of_ge hn hP
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn.1)
    linarith
  · have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1n
    have hlog2_le : (1 / 2 : ℝ) ≤ Real.log n :=
      half_le_log_two_le_one.1.trans (Real.log_le_log two_pos h2n)
    have hP_le : (n.maxPrimeFac : ℝ) ≤ (52 ^ 4 : ℝ) := by exact_mod_cast hP.le
    nlinarith

/-! ### 5. Erdős (1944) Lemmas 2 & 3 -/

/-- **Erdős (1944) Lemma 2 — Explicit Bertrand Form** (no PNT required!):
for any highly composite `n` with `512 ≤ n.maxPrimeFac` and any prime `q` satisfying
`n.maxPrimeFac < 2 * q` and `q ≤ n.maxPrimeFac`, we have `n.factorization q = 1`. -/
theorem factorization_eq_one_of_lt_two_mul_of_maxPrimeFac_ge {n q : ℕ}
    (hn : IsHighlyComposite n) (hP : 512 ≤ n.maxPrimeFac) (hq : q.Prime)
    (hPq : n.maxPrimeFac < 2 * q) (hqP : q ≤ n.maxPrimeFac) :
    n.factorization q = 1 := by
  set P := n.maxPrimeFac
  have h1 : 1 ≤ n.factorization q := one_le_factorization_of_le_maxPrimeFac hn hq hqP
  by_contra hne
  have hκ2 : 2 ≤ n.factorization q := by omega
  obtain ⟨q₃, hq₃, hq₃_gt, hq₃_le⟩ := Nat.exists_prime_lt_and_le_two_mul (P / 8) (by omega)
  obtain ⟨q₂, hq₂, hq₂_gt, hq₂_le⟩ := Nat.exists_prime_lt_and_le_two_mul (P / 4) (by omega)
  obtain ⟨P₁, hP₁, hP₁_gt, hP₁_le⟩ := Nat.exists_prime_lt_and_le_two_mul P (by omega)
  obtain ⟨P₂, hP₂, hP₂_gt, hP₂_le⟩ := Nat.exists_prime_lt_and_le_two_mul P₁ (by omega)
  have hord : q₃ < q₂ ∧ q₂ < q ∧ q ≤ P ∧ P < P₁ ∧ P₁ < P₂ := by omega
  let A : Finset ℕ := {q₃, q₂, q}
  let B : Finset ℕ := {P₁, P₂}
  have hq₃_not : q₃ ∉ ({q₂, q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hq₂_ne : q₂ ≠ q := by omega
  have hP₁_ne : P₁ ≠ P₂ := by omega
  have hA_card : A.card = 3 := by
    simp [A, hq₃_not, hq₂_ne]
  have hB_card : B.card = 2 := by
    simp [B, hP₁_ne]
  have hA_prod : ∏ r ∈ A, r = q₃ * q₂ * q := by
    simp only [A, Finset.prod_insert hq₃_not, Finset.prod_pair hq₂_ne]
    ring
  have hB_prod : ∏ p ∈ B, p = P₁ * P₂ := by
    simp [B, Finset.prod_pair hP₁_ne]
  have hA_prime : ∀ r ∈ A, r.Prime := by
    intro r hr
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have hB_prime : ∀ p ∈ B, p.Prime := by
    intro p hp
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hA_le_q : ∀ r ∈ A, r ≤ q := by
    intro r hr
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> omega
  have hA_dvd : ∀ r ∈ A, r ∣ n := fun r hr =>
    prime_dvd_of_le_maxPrimeFac hn (hA_prime r hr) ((hA_le_q r hr).trans hqP)
  have hPA_dvd : (∏ r ∈ A, r) ∣ n := prod_primes_dvd_of_forall_dvd hA_prime hA_dvd
  have hPA_pos : 0 < ∏ r ∈ A, r := Finset.prod_pos fun r hr => (hA_prime r hr).pos
  have hPB_pos : 0 < ∏ p ∈ B, p := Finset.prod_pos fun p hp => (hB_prime p hp).pos
  have hdiv_pos : 0 < n / ∏ r ∈ A, r := Nat.div_pos (Nat.le_of_dvd hn.1 hPA_dvd) hPA_pos
  let n₁ := (n / ∏ r ∈ A, r) * ∏ p ∈ B, p
  have hn₁_one : 1 ≤ n₁ := mul_pos hdiv_pos hPB_pos
  have hPB_lt_PA : ∏ p ∈ B, p < ∏ r ∈ A, r := by
    rw [hB_prod, hA_prod]
    have h8 : P < 8 * q₃ := by omega
    have h4 : P < 4 * q₂ := by omega
    have hP2_4 : P₂ ≤ 4 * P := by omega
    have hcube : P * P * P < (8 * q₃) * (4 * q₂) * (2 * q) := by
      have h84 : P * P < (8 * q₃) * (4 * q₂) := Nat.mul_lt_mul'' h8 h4
      exact Nat.mul_lt_mul'' h84 hPq
    have hsq : P₁ * P₂ ≤ 8 * (P * P) := by nlinarith
    nlinarith
  have hn₁_lt : n₁ < n := by
    calc
      n₁ = (n / ∏ r ∈ A, r) * ∏ p ∈ B, p := rfl
      _ < (n / ∏ r ∈ A, r) * ∏ r ∈ A, r := Nat.mul_lt_mul_of_pos_left hPB_lt_PA hdiv_pos
      _ = n := Nat.div_mul_cancel hPA_dvd
  have hB_not_dvd : ∀ p ∈ B, ¬ p ∣ (n / ∏ r ∈ A, r) := by
    intro p hp hdvd_div
    have hdvd_n : p ∣ n :=
      dvd_of_mul_right_dvd ((Nat.div_mul_cancel hPA_dvd) ▸ mul_dvd_mul_right hdvd_div (∏ r ∈ A, r))
    have hp_le : p ≤ P := Nat.le_maxPrimeFac hn.ne_zero (hB_prime p hp) hdvd_n
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> omega
  have hσ_mul := sigma_zero_mul_prod_primes_of_forall_not_dvd hdiv_pos.ne' hB_prime hB_not_dvd
  rw [hB_card] at hσ_mul
  have hσ_div := prod_mul_sigma_zero_div_prod_primes hn.ne_zero hA_prime hA_dvd
  have hratio :
      8 * ∏ r ∈ A, (n.factorization r + 1) ≤ 27 * ∏ r ∈ A, n.factorization r := by
    calc
      8 * ∏ r ∈ A, (n.factorization r + 1)
          = (∏ _r ∈ A, 2) * ∏ r ∈ A, (n.factorization r + 1) := by
              rw [Finset.prod_const, hA_card]; ring
      _ = ∏ r ∈ A, (2 * (n.factorization r + 1)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ r ∈ A, (3 * n.factorization r) := by
            refine Finset.prod_le_prod fun r hr => ?_
            have hr_fac : 2 ≤ n.factorization r :=
              hκ2.trans
                (factorization_anti_le_of_isHighlyComposite hn (hA_prime r hr) hq (hA_le_q r hr))
            omega
      _ = (∏ _r ∈ A, 3) * ∏ r ∈ A, n.factorization r := Finset.prod_mul_distrib
      _ = 27 * ∏ r ∈ A, n.factorization r := by
            rw [Finset.prod_const, hA_card]; ring
  have hprod_pos : 0 < ∏ r ∈ A, (n.factorization r + 1) :=
    Finset.prod_pos fun _ _ => Nat.succ_pos _
  have hcoef_lt : ∏ r ∈ A, (n.factorization r + 1) < 4 * ∏ r ∈ A, n.factorization r := by
    omega
  have hσ_n_pos : 0 < σ 0 n := sigma_zero_pos hn.1
  have hσ_lt_mul :
      (∏ r ∈ A, (n.factorization r + 1)) * σ 0 n <
        (∏ r ∈ A, (n.factorization r + 1)) * σ 0 n₁ := by
    calc
      (∏ r ∈ A, (n.factorization r + 1)) * σ 0 n
          < (4 * ∏ r ∈ A, n.factorization r) * σ 0 n :=
            Nat.mul_lt_mul_of_pos_right hcoef_lt hσ_n_pos
      _ = 4 * ((∏ r ∈ A, n.factorization r) * σ 0 n) := by ring
      _ = 4 * ((∏ r ∈ A, (n.factorization r + 1)) * σ 0 (n / ∏ r ∈ A, r)) := by rw [← hσ_div]
      _ = (∏ r ∈ A, (n.factorization r + 1)) * (2 ^ 2 * σ 0 (n / ∏ r ∈ A, r)) := by ring
      _ = (∏ r ∈ A, (n.factorization r + 1)) * σ 0 n₁ := by rw [← hσ_mul]
  have hσ_lt : σ 0 n < σ 0 n₁ := Nat.lt_of_mul_lt_mul_left hσ_lt_mul
  exact (hn.2 n₁ hn₁_one hn₁_lt).not_gt hσ_lt

/-- **Erdős (1944) Lemma 2 — Eventual Form**:
for all sufficiently large `n`, if `n` is highly composite and `q` is a prime with
`(n.maxPrimeFac : ℝ) / 2 < q ≤ n.maxPrimeFac`, then `n.factorization q = 1`. -/
theorem eventually_erdos_lemma_two :
    ∀ᶠ n : ℕ in atTop, IsHighlyComposite n →
      ∀ q : ℕ, q.Prime → (n.maxPrimeFac : ℝ) / 2 < (q : ℝ) → q ≤ n.maxPrimeFac →
        n.factorization q = 1 := by
  let N₀ : ℕ := ⌈Real.exp (24 * 512)⌉₊ + 1
  filter_upwards [eventually_ge_atTop N₀] with n hnN₀ hn q hq hPq hqP
  have hexp_le : Real.exp (24 * 512) ≤ (n : ℝ) := by
    have h1 : Real.exp (24 * 512) ≤ (⌈Real.exp (24 * 512)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (24 * 512)⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans hnN₀
    linarith
  have hlog_ge : (24 * 512 : ℝ) ≤ Real.log n := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hlb := div_twenty_four_mul_log_le_maxPrimeFac hn
  have hP512 : 512 ≤ n.maxPrimeFac := by
    have hPR : (512 : ℝ) ≤ (n.maxPrimeFac : ℝ) := by linarith
    exact_mod_cast hPR
  have hPq_nat : n.maxPrimeFac < 2 * q := by
    have hPR : (n.maxPrimeFac : ℝ) < (2 * q : ℝ) := by linarith
    exact_mod_cast hPR
  exact factorization_eq_one_of_lt_two_mul_of_maxPrimeFac_ge hn hP512 hq hPq_nat hqP

/-- Eventually `(x, (1 + ε) * x]` contains at least `k` distinct primes (iterated `WeakPNT`). -/
theorem eventually_exists_finset_primes_Ioc (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ S : Finset ℕ,
      S.card = k ∧ ∀ p ∈ S, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (1 + ε) * x := by
  induction k generalizing ε with
  | zero =>
    exact Eventually.of_forall fun _ => ⟨∅, by simp, by simp⟩
  | succ k ih =>
    let δ : ℝ := min (ε / 3) 1
    have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hδ_le3 : δ ≤ ε / 3 := min_le_left _ _
    have hδ_sq : (1 + δ) * (1 + δ) ≤ 1 + ε := by nlinarith
    have h1 : ∀ᶠ x : ℝ in atTop, ∃ S : Finset ℕ,
        S.card = k ∧ ∀ p ∈ S, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (1 + δ) * x := ih hδ_pos
    have h2 : ∀ᶠ x : ℝ in atTop, ∃ p₀ : ℕ,
        p₀.Prime ∧ (p₀ : ℝ) ∈ Set.Ioc ((1 + δ) * x) ((1 + δ) * ((1 + δ) * x)) :=
      (tendsto_id.const_mul_atTop (by linarith : 0 < 1 + δ)).eventually
        (Nat.eventually_exists_prime_mem_Ioc hδ_pos)
    filter_upwards [h1, h2, eventually_gt_atTop 0] with x ⟨S, hScard, hS⟩ ⟨p₀, hp₀, hp₀I⟩ hx
    rw [Set.mem_Ioc] at hp₀I
    have hp₀_not : p₀ ∉ S := by
      intro hm
      have hle := (hS p₀ hm).2.2
      linarith [hp₀I.1]
    refine ⟨insert p₀ S, by rw [Finset.card_insert_of_notMem hp₀_not, hScard], ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · refine ⟨hp₀, ?_, ?_⟩
      · nlinarith [hp₀I.1]
      · nlinarith [hp₀I.2]
    · obtain ⟨hpp, hgt, hle⟩ := hS p hpS
      exact ⟨hpp, hgt, by nlinarith⟩

/-- Eventually `((1 - ε) * x, x]` contains at least `k` distinct primes (`0 < ε < 1`). -/
theorem eventually_exists_finset_primes_Ioc_sub (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ S : Finset ℕ,
      S.card = k ∧ ∀ p ∈ S, p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  let ε' : ℝ := ε / (1 - ε)
  have h1e : 0 < 1 - ε := by linarith
  have hε'_pos : 0 < ε' := div_pos hε0 h1e
  have heq : ∀ x : ℝ, (1 + ε') * ((1 - ε) * x) = x := fun x => by
    dsimp [ε']
    field_simp [h1e.ne']
    ring
  filter_upwards [(tendsto_id.const_mul_atTop h1e).eventually
    (eventually_exists_finset_primes_Ioc k hε'_pos)] with x ⟨S, hScard, hS⟩
  refine ⟨S, hScard, fun p hp => ?_⟩
  obtain ⟨hpp, hgt, hle⟩ := hS p hp
  simp only [id_eq] at hgt hle
  rw [heq x] at hle
  exact ⟨hpp, hgt, hle⟩

/-- **Erdős (1944) Lemma 3 — Part 1 (`q > 2 √P → κ_q ≤ 2`)**:
for all sufficiently large `n`, if `n` is highly composite and `q` is a prime with
`2 * Real.sqrt n.maxPrimeFac < q`, then `n.factorization q ≤ 2`. -/
theorem eventually_factorization_le_two_of_two_mul_sqrt_lt :
    ∀ᶠ n : ℕ in atTop, IsHighlyComposite n →
      ∀ q : ℕ, q.Prime → 2 * Real.sqrt n.maxPrimeFac < (q : ℝ) →
        n.factorization q ≤ 2 := by
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (eventually_exists_finset_primes_Ioc 2 (by norm_num : (0 : ℝ) < 1 / 10))
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    (eventually_exists_finset_primes_Ioc_sub 4 (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (1 / 10 : ℝ) < 1))
  let P₀ : ℝ := max (max X₁ 10) ((max X₂ 1) ^ 2)
  let N₀ : ℕ := ⌈Real.exp (24 * P₀)⌉₊ + 1
  filter_upwards [eventually_ge_atTop N₀] with n hnN₀ hn q hq hq_gt
  set P := n.maxPrimeFac
  by_cases hqP : q ≤ P
  · have hexp_le : Real.exp (24 * P₀) ≤ (n : ℝ) := by
      have h1 : Real.exp (24 * P₀) ≤ (⌈Real.exp (24 * P₀)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp (24 * P₀)⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans hnN₀
      linarith
    have hlog_ge : 24 * P₀ ≤ Real.log n := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at h
    have hPR_ge : P₀ ≤ (P : ℝ) := by
      linarith [div_twenty_four_mul_log_le_maxPrimeFac hn]
    have hPX₁ : X₁ ≤ (P : ℝ) := (le_max_left X₁ 10).trans ((le_max_left _ _).trans hPR_ge)
    have hP10 : (10 : ℝ) ≤ (P : ℝ) := (le_max_right X₁ 10).trans ((le_max_left _ _).trans hPR_ge)
    have hqX₂ : X₂ ≤ (q : ℝ) := by
      have hsq : (max X₂ 1) ^ 2 ≤ (P : ℝ) := (le_max_right _ _).trans hPR_ge
      have hmax_nn : 0 ≤ max X₂ 1 := by positivity
      have hsqrt_ge : max X₂ 1 ≤ Real.sqrt P := by
        rw [← Real.sqrt_sq hmax_nn]
        exact Real.sqrt_le_sqrt hsq
      have hX₂_le : X₂ ≤ max X₂ 1 := le_max_left _ _
      have h1_le : (1 : ℝ) ≤ max X₂ 1 := le_max_right _ _
      linarith
    by_contra hlt
    have hκ3 : 3 ≤ n.factorization q := by omega
    obtain ⟨B, hBcard, hB⟩ := hX₁ (P : ℝ) hPX₁
    obtain ⟨A, hAcard, hA⟩ := hX₂ (q : ℝ) hqX₂
    have hA_prime : ∀ r ∈ A, r.Prime := fun r hr => (hA r hr).1
    have hB_prime : ∀ p ∈ B, p.Prime := fun p hp => (hB p hp).1
    have hA_le_q : ∀ r ∈ A, r ≤ q := fun r hr => Nat.cast_le.mp (hA r hr).2.2
    have hA_dvd : ∀ r ∈ A, r ∣ n := fun r hr =>
      prime_dvd_of_le_maxPrimeFac hn (hA_prime r hr) ((hA_le_q r hr).trans hqP)
    have hPA_dvd : (∏ r ∈ A, r) ∣ n := prod_primes_dvd_of_forall_dvd hA_prime hA_dvd
    have hPA_pos : 0 < ∏ r ∈ A, r := Finset.prod_pos fun r hr => (hA_prime r hr).pos
    have hPB_pos : 0 < ∏ p ∈ B, p := Finset.prod_pos fun p hp => (hB_prime p hp).pos
    have hdiv_pos : 0 < n / ∏ r ∈ A, r := Nat.div_pos (Nat.le_of_dvd hn.1 hPA_dvd) hPA_pos
    let n₁ := (n / ∏ r ∈ A, r) * ∏ p ∈ B, p
    have hn₁_one : 1 ≤ n₁ := mul_pos hdiv_pos hPB_pos
    have hPB_lt_PA : ∏ p ∈ B, p < ∏ r ∈ A, r := by
      have hPB_real : ((∏ p ∈ B, p : ℕ) : ℝ) ≤ ((11 / 10 : ℝ) * P) ^ 2 := by
        rw [Nat.cast_prod, ← hBcard, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
        linarith [(hB p hp).2.2]
      have hPA_real : ((9 / 10 : ℝ) * q) ^ 4 ≤ ((∏ r ∈ A, r : ℕ) : ℝ) := by
        rw [Nat.cast_prod, ← hAcard, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r hr => ?_
        linarith [(hA r hr).2.1]
      have h9q : (18 / 10 : ℝ) * Real.sqrt P < (9 / 10 : ℝ) * q := by linarith
      have hsqrt_nn : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
      have hsqrt_sq : (Real.sqrt P) ^ 2 = (P : ℝ) := Real.sq_sqrt (by linarith)
      have hpow4 : ((18 / 10 : ℝ) * Real.sqrt P) ^ 4 < ((9 / 10 : ℝ) * q) ^ 4 := by
        exact pow_lt_pow_left₀ h9q (by positivity) (by decide)
      have h18_4 : ((18 / 10 : ℝ) * Real.sqrt P) ^ 4 = (104976 / 10000 : ℝ) * (P : ℝ) ^ 2 := by
        calc
          ((18 / 10 : ℝ) * Real.sqrt P) ^ 4
              = (18 / 10 : ℝ) ^ 4 * ((Real.sqrt P) ^ 2) ^ 2 := by ring
          _ = (104976 / 10000 : ℝ) * (P : ℝ) ^ 2 := by
              rw [hsqrt_sq]
              norm_num
      have hlt_real : ((∏ p ∈ B, p : ℕ) : ℝ) < ((∏ r ∈ A, r : ℕ) : ℝ) := by nlinarith
      exact Nat.cast_lt.mp hlt_real
    have hn₁_lt : n₁ < n := by
      calc
        n₁ = (n / ∏ r ∈ A, r) * ∏ p ∈ B, p := rfl
        _ < (n / ∏ r ∈ A, r) * ∏ r ∈ A, r := Nat.mul_lt_mul_of_pos_left hPB_lt_PA hdiv_pos
        _ = n := Nat.div_mul_cancel hPA_dvd
    have hB_not_dvd : ∀ p ∈ B, ¬ p ∣ (n / ∏ r ∈ A, r) := by
      intro p hp hdvd_div
      have hdvd_n : p ∣ n :=
        dvd_of_mul_right_dvd ((Nat.div_mul_cancel hPA_dvd) ▸ mul_dvd_mul_right hdvd_div (∏ r ∈ A, r))
      have hp_le : (p : ℝ) ≤ (P : ℝ) :=
        Nat.cast_le.mpr (Nat.le_maxPrimeFac hn.ne_zero (hB_prime p hp) hdvd_n)
      linarith [(hB p hp).2.1]
    have hσ_mul := sigma_zero_mul_prod_primes_of_forall_not_dvd hdiv_pos.ne' hB_prime hB_not_dvd
    rw [hBcard] at hσ_mul
    have hσ_div := prod_mul_sigma_zero_div_prod_primes hn.ne_zero hA_prime hA_dvd
    have hratio :
        81 * ∏ r ∈ A, (n.factorization r + 1) ≤ 256 * ∏ r ∈ A, n.factorization r := by
      calc
        81 * ∏ r ∈ A, (n.factorization r + 1)
            = (∏ _r ∈ A, 3) * ∏ r ∈ A, (n.factorization r + 1) := by
                rw [Finset.prod_const, hAcard]; ring
        _ = ∏ r ∈ A, (3 * (n.factorization r + 1)) := Finset.prod_mul_distrib.symm
        _ ≤ ∏ r ∈ A, (4 * n.factorization r) := by
              refine Finset.prod_le_prod fun r hr => ?_
              have hr_fac : 3 ≤ n.factorization r :=
                hκ3.trans
                  (factorization_anti_le_of_isHighlyComposite hn (hA_prime r hr) hq (hA_le_q r hr))
              omega
        _ = (∏ _r ∈ A, 4) * ∏ r ∈ A, n.factorization r := Finset.prod_mul_distrib
        _ = 256 * ∏ r ∈ A, n.factorization r := by
              rw [Finset.prod_const, hAcard]; ring
    have hprod_pos : 0 < ∏ r ∈ A, (n.factorization r + 1) :=
      Finset.prod_pos fun _ _ => Nat.succ_pos _
    have hcoef_lt : ∏ r ∈ A, (n.factorization r + 1) < 4 * ∏ r ∈ A, n.factorization r := by
      omega
    have hσ_lt_mul :
        (∏ r ∈ A, (n.factorization r + 1)) * σ 0 n <
          (∏ r ∈ A, (n.factorization r + 1)) * σ 0 n₁ := by
      calc
        (∏ r ∈ A, (n.factorization r + 1)) * σ 0 n
            < (4 * ∏ r ∈ A, n.factorization r) * σ 0 n :=
              Nat.mul_lt_mul_of_pos_right hcoef_lt (sigma_zero_pos hn.1)
        _ = 4 * ((∏ r ∈ A, n.factorization r) * σ 0 n) := by ring
        _ = 4 * ((∏ r ∈ A, (n.factorization r + 1)) * σ 0 (n / ∏ r ∈ A, r)) := by rw [← hσ_div]
        _ = (∏ r ∈ A, (n.factorization r + 1)) * (2 ^ 2 * σ 0 (n / ∏ r ∈ A, r)) := by ring
        _ = (∏ r ∈ A, (n.factorization r + 1)) * σ 0 n₁ := by rw [← hσ_mul]
    exact (hn.2 n₁ hn₁_one hn₁_lt).not_gt (Nat.lt_of_mul_lt_mul_left hσ_lt_mul)
  · have hndvd : ¬ q ∣ n := fun hdvd => hqP (Nat.le_maxPrimeFac hn.ne_zero hq hdvd)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
    decide

/-- **Erdős (1944) Lemma 3 — Part 2 (`q < 4 √P → 2 ≤ κ_q`)**:
for all sufficiently large `n`, if `n` is highly composite and `q` is a prime with
`(q : ℝ) < 4 * Real.sqrt n.maxPrimeFac`, then `2 ≤ n.factorization q`. -/
theorem eventually_two_le_factorization_of_lt_four_mul_sqrt :
    ∀ᶠ n : ℕ in atTop, IsHighlyComposite n →
      ∀ q : ℕ, q.Prime → (q : ℝ) < 4 * Real.sqrt n.maxPrimeFac →
        2 ≤ n.factorization q := by
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (eventually_exists_finset_primes_Ioc 7 (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    (eventually_exists_finset_primes_Ioc_sub 4 (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (1 / 10 : ℝ) < 1))
  let P₀ : ℝ := max (max X₂ (10 ^ 11 : ℝ)) ((max X₁ 1) ^ 2)
  let N₀ : ℕ := ⌈Real.exp (24 * P₀)⌉₊ + 1
  filter_upwards [eventually_ge_atTop N₀] with n hnN₀ hn q hq hq_lt
  set P := n.maxPrimeFac
  have hexp_le : Real.exp (24 * P₀) ≤ (n : ℝ) := by
    have h1 : Real.exp (24 * P₀) ≤ (⌈Real.exp (24 * P₀)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (24 * P₀)⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans hnN₀
    linarith
  have hlog_ge : 24 * P₀ ≤ Real.log n := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hPR_ge : P₀ ≤ (P : ℝ) := by
    linarith [div_twenty_four_mul_log_le_maxPrimeFac hn]
  have hPX₂ : X₂ ≤ (P : ℝ) := (le_max_left X₂ _).trans ((le_max_left _ _).trans hPR_ge)
  have hP11 : (10 ^ 11 : ℝ) ≤ (P : ℝ) :=
    (le_max_right X₂ _).trans ((le_max_left _ _).trans hPR_ge)
  have hP512 : 512 ≤ P := by
    have h512R : (512 : ℝ) ≤ (P : ℝ) := by linarith
    exact_mod_cast h512R
  have hsqrt_sq : (Real.sqrt P) ^ 2 = (P : ℝ) := Real.sq_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr (by linarith)
  have h4sqrt_X₁ : X₁ ≤ 4 * Real.sqrt P := by
    have hsq : (max X₁ 1) ^ 2 ≤ (P : ℝ) := (le_max_right _ _).trans hPR_ge
    have hmax_nn : 0 ≤ max X₁ 1 := by positivity
    have hsqrt_ge : max X₁ 1 ≤ Real.sqrt P := by
      rw [← Real.sqrt_sq hmax_nn]
      exact Real.sqrt_le_sqrt hsq
    linarith [le_max_left X₁ 1, le_max_right X₁ 1]
  by_contra hlt
  have hκ1 : n.factorization q ≤ 1 := by omega
  obtain ⟨B, hBcard, hB⟩ := hX₁ (4 * Real.sqrt P) h4sqrt_X₁
  obtain ⟨A, hAcard, hA⟩ := hX₂ (P : ℝ) hPX₂
  have hA_prime : ∀ r ∈ A, r.Prime := fun r hr => (hA r hr).1
  have hB_prime : ∀ p ∈ B, p.Prime := fun p hp => (hB p hp).1
  have h5sqrt_lt_halfP : 5 * Real.sqrt P < (1 / 2 : ℝ) * P := by
    nlinarith [sq_nonneg (Real.sqrt P - 10)]
  have hA_fac_one : ∀ r ∈ A, n.factorization r = 1 := by
    intro r hr
    have hr_gt : P < 2 * r := by
      have hrR : (P : ℝ) < (2 * r : ℝ) := by linarith [(hA r hr).2.1]
      exact_mod_cast hrR
    have hr_le : r ≤ P := Nat.cast_le.mp (hA r hr).2.2
    exact factorization_eq_one_of_lt_two_mul_of_maxPrimeFac_ge hn hP512 (hA_prime r hr) hr_gt hr_le
  have hA_dvd : ∀ r ∈ A, r ∣ n := fun r hr =>
    ((hA_prime r hr).dvd_iff_one_le_factorization hn.ne_zero).mpr (by rw [hA_fac_one r hr])
  have hPA_dvd : (∏ r ∈ A, r) ∣ n := prod_primes_dvd_of_forall_dvd hA_prime hA_dvd
  have hPA_pos : 0 < ∏ r ∈ A, r := Finset.prod_pos fun r hr => (hA_prime r hr).pos
  have hPB_pos : 0 < ∏ p ∈ B, p := Finset.prod_pos fun p hp => (hB_prime p hp).pos
  have hdiv_pos : 0 < n / ∏ r ∈ A, r := Nat.div_pos (Nat.le_of_dvd hn.1 hPA_dvd) hPA_pos
  have hB_fac_div_one : ∀ p ∈ B, (n / ∏ r ∈ A, r).factorization p = 1 := by
    intro p hp
    have hp_not_A : p ∉ A := by
      intro hpA
      have hp_le : (p : ℝ) ≤ 5 * Real.sqrt P := by linarith [(hB p hp).2.2]
      have hp_gt : (9 / 10 : ℝ) * P < (p : ℝ) := by linarith [(hA p hpA).2.1]
      linarith
    rw [Nat.factorization_div hPA_dvd, Finsupp.tsub_apply,
      factorization_prod_primes_eq_zero_of_notMem hA_prime hp_not_A, Nat.sub_zero]
    have hqp : q < p := by
      have hqpR : (q : ℝ) < (p : ℝ) := hq_lt.trans (hB p hp).2.1
      exact Nat.cast_lt.mp hqpR
    have hpP : p ≤ P := by
      have hpPR : (p : ℝ) ≤ (P : ℝ) := by linarith [(hB p hp).2.2]
      exact Nat.cast_le.mp hpPR
    have hge1 : 1 ≤ n.factorization p := one_le_factorization_of_le_maxPrimeFac hn (hB_prime p hp) hpP
    have hle1 : n.factorization p ≤ 1 :=
      (factorization_anti_of_isHighlyComposite hn hq (hB_prime p hp) hqp).trans hκ1
    omega
  let n₁ := (n / ∏ r ∈ A, r) * ∏ p ∈ B, p
  have hn₁_one : 1 ≤ n₁ := mul_pos hdiv_pos hPB_pos
  have hPB_lt_PA : ∏ p ∈ B, p < ∏ r ∈ A, r := by
    have hPB_real : ((∏ p ∈ B, p : ℕ) : ℝ) ≤ (5 * Real.sqrt P) ^ 7 := by
      rw [Nat.cast_prod, ← hBcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      linarith [(hB p hp).2.2]
    have hPA_real : ((9 / 10 : ℝ) * P) ^ 4 ≤ ((∏ r ∈ A, r : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← hAcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r hr => ?_
      linarith [(hA r hr).2.1]
    have hsq_cmp : ((5 * Real.sqrt P) ^ 7) ^ 2 < (((9 / 10 : ℝ) * P) ^ 4) ^ 2 := by
      have hL : ((5 * Real.sqrt P) ^ 7) ^ 2 = (5 : ℝ) ^ 14 * (P : ℝ) ^ 7 := by
        calc
          ((5 * Real.sqrt P) ^ 7) ^ 2
              = (5 : ℝ) ^ 14 * ((Real.sqrt P) ^ 2) ^ 7 := by ring
          _ = (5 : ℝ) ^ 14 * (P : ℝ) ^ 7 := by rw [hsqrt_sq]
      have hR : (((9 / 10 : ℝ) * P) ^ 4) ^ 2 = (9 / 10 : ℝ) ^ 8 * (P : ℝ) ^ 8 := by ring
      rw [hL, hR]
      have hP7_pos : 0 < (P : ℝ) ^ 7 := by positivity
      have hconst : (5 : ℝ) ^ 14 < (9 / 10 : ℝ) ^ 8 * (P : ℝ) := by nlinarith
      nlinarith
    have hmid : (5 * Real.sqrt P) ^ 7 < ((9 / 10 : ℝ) * P) ^ 4 := by
      nlinarith [pow_pos (by positivity : 0 < 5 * Real.sqrt P) 7,
        pow_pos (by positivity : 0 < (9 / 10 : ℝ) * P) 4]
    have hlt_real : ((∏ p ∈ B, p : ℕ) : ℝ) < ((∏ r ∈ A, r : ℕ) : ℝ) := by linarith
    exact Nat.cast_lt.mp hlt_real
  have hn₁_lt : n₁ < n := by
    calc
      n₁ = (n / ∏ r ∈ A, r) * ∏ p ∈ B, p := rfl
      _ < (n / ∏ r ∈ A, r) * ∏ r ∈ A, r := Nat.mul_lt_mul_of_pos_left hPB_lt_PA hdiv_pos
      _ = n := Nat.div_mul_cancel hPA_dvd
  have hσ_mul := two_pow_mul_sigma_zero_mul_prod_primes_of_forall_eq_one
    hdiv_pos.ne' hB_prime hB_fac_div_one
  rw [hBcard] at hσ_mul
  have hσ_div := two_pow_mul_sigma_zero_div_prod_primes_of_forall_eq_one
    hn.ne_zero hA_prime hA_fac_one
  rw [hAcard] at hσ_div
  have hσ_eq : 2 ^ 11 * σ 0 n₁ = 3 ^ 7 * σ 0 n := by
    calc
      2 ^ 11 * σ 0 n₁ = 2 ^ 4 * (2 ^ 7 * σ 0 n₁) := by ring
      _ = 2 ^ 4 * (3 ^ 7 * σ 0 (n / ∏ r ∈ A, r)) := by rw [hσ_mul]
      _ = 3 ^ 7 * (2 ^ 4 * σ 0 (n / ∏ r ∈ A, r)) := by ring
      _ = 3 ^ 7 * σ 0 n := by rw [hσ_div]
  have hσ_n_pos : 0 < σ 0 n := sigma_zero_pos hn.1
  have hσ_lt : σ 0 n < σ 0 n₁ := by omega
  exact (hn.2 n₁ hn₁_one hn₁_lt).not_gt hσ_lt

/-- **Erdős (1944) Lemma 3**:
for all sufficiently large `n`, if `n` is highly composite and `q` is a prime satisfying
`2 * Real.sqrt n.maxPrimeFac < q < 4 * Real.sqrt n.maxPrimeFac`, then `n.factorization q = 2`. -/
theorem eventually_erdos_lemma_three :
    ∀ᶠ n : ℕ in atTop, IsHighlyComposite n →
      ∀ q : ℕ, q.Prime →
        2 * Real.sqrt n.maxPrimeFac < (q : ℝ) →
        (q : ℝ) < 4 * Real.sqrt n.maxPrimeFac →
        n.factorization q = 2 := by
  filter_upwards [eventually_factorization_le_two_of_two_mul_sqrt_lt,
    eventually_two_le_factorization_of_lt_four_mul_sqrt] with n hle hge hn q hq hgt hlt
  exact le_antisymm (hle hn q hq hgt) (hge hn q hq hlt)

end Erdos381
