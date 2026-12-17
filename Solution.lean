module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Filter.AtTopBot.Basic
import Erdos381

/-!
# Proof of Erdős Problem #381 (`JSP-000315`) — Palomar Solution Module

Authors: Tyler Wildberger (ORCID: 0009-0004-8896-0539) and Anugya Sood (Department of Philosophy,
The Hebrew University of Jerusalem, ORCID: 0009-0007-0497-5998)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

The public definitions and theorem statements below are copied verbatim from `Challenge.lean` and
discharged unconditionally (`0` `sorry`s, `0` custom axioms, `0` `native_decide`) by the
kernel-verified proofs in `Erdos381`.
-/

@[expose] public section

open Filter
open scoped ArithmeticFunction.sigma

namespace Erdos381Challenge

/-- A positive integer `n` is *highly composite* (Ramanujan 1915; OEIS A002182) if `1 ≤ n` and every
positive integer `m < n` has strictly fewer divisors: `σ 0 m < σ 0 n`. -/
def IsHighlyComposite (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → σ 0 m < σ 0 n

/-- `highlyCompositeCount x` (`Q(x)` for real thresholds `x : ℝ`) counts the highly composite
numbers in `[1, x]`. -/
noncomputable def highlyCompositeCount (x : ℝ) : ℕ :=
  {n : ℕ | IsHighlyComposite n ∧ (n : ℝ) ≤ x}.ncard

/-- Direct `Nat.divisors.card` formulation of highly composite numbers (`0 < n` and every smaller
positive integer `m < n` satisfies `m.divisors.card < n.divisors.card`). -/
def IsHighlyCompositeDivisors (n : ℕ) : Prop :=
  0 < n ∧ ∀ m < n, 0 < m → m.divisors.card < n.divisors.card

instance instDecidableIsHighlyCompositeDivisors (n : ℕ) :
    Decidable (IsHighlyCompositeDivisors n) := by
  unfold IsHighlyCompositeDivisors
  infer_instance

/-- Computable natural-number counting function `Q(x)` of highly composite numbers `≤ x`. -/
def highlyCompositeCountNat (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter IsHighlyCompositeDivisors).card

private lemma isHighlyComposite_eq :
    @IsHighlyComposite = @Erdos381.IsHighlyComposite :=
  rfl

private lemma highlyCompositeCount_eq :
    @highlyCompositeCount = @Erdos381.highlyCompositeCount :=
  rfl

private lemma isHighlyCompositeDivisors_iff (n : ℕ) :
    IsHighlyCompositeDivisors n ↔ Erdos381.IsHighlyComposite n := by
  rw [IsHighlyCompositeDivisors, Erdos381.isHighlyComposite_iff_divisors_card]
  exact ⟨fun ⟨hn, hm⟩ => ⟨hn, fun m hm1 hmn => hm m hmn hm1⟩,
    fun ⟨hn, hm⟩ => ⟨hn, fun m hmn hm1 => hm m hm1 hmn⟩⟩

private lemma highlyCompositeCountNat_eq (x : ℕ) :
    highlyCompositeCountNat x = Erdos381.highlyCompositeCount (x : ℝ) := by
  rw [highlyCompositeCountNat, Erdos381.highlyCompositeCount_natCast]
  exact congrArg Finset.card (Finset.filter_congr fun n _ => isHighlyCompositeDivisors_iff n)

/-- **Erdős (1944) Pointwise Consecutive Highly Composite Gap Bound:**
There exists `c > 0` such that every sufficiently large highly composite number `n` is followed by
another highly composite number `n₁` satisfying `n < n₁ ≤ n * (1 + (log n)^(-c))`. -/
theorem erdos_pointwise_next_hcn_gap :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop,
        IsHighlyComposite n →
          ∃ n₁ : ℕ, IsHighlyComposite n₁ ∧ n < n₁ ∧
            (n₁ : ℝ) ≤ (n : ℝ) * (1 + (Real.log n) ^ (-c)) :=
  Erdos381.erdos_pointwise_next_hcn_gap

/-- **Erdős (1944) Lower Bound (`[Er44]`):**
There exists an explicit constant `c > 0` such that `(log x)^(1 + c) ≤ Q(x)` for all sufficiently
large `x : ℝ`. -/
theorem erdos_1944_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (1 + c) ≤ (highlyCompositeCount x : ℝ) :=
  Erdos381.erdos_1944_lower_bound

/-- **Nicolas (1971) Upper Bound (`[Ni71]`):**
There exists a finite constant `C > 0` such that `Q(x) ≤ (log x)^C` for all sufficiently large
`x : ℝ`. -/
theorem nicolas_1971_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in atTop, (highlyCompositeCount x : ℝ) ≤ (Real.log x) ^ C :=
  Erdos381.nicolas_1971_upper_bound

/-- **`JSP-000315` Full Two-Sided Power-of-Logarithm Growth Determination (`x : ℝ`):**
There exist real constants `0 < c` and `1 + c ≤ C` such that
`(log x)^(1 + c) ≤ Q(x) ≤ (log x)^C` for all sufficiently large `x : ℝ`. -/
theorem jsp_000315_highly_composite_growth :
    ∃ c C : ℝ, 0 < c ∧ 1 + c ≤ C ∧
      ∀ᶠ x : ℝ in atTop,
        (Real.log x) ^ (1 + c) ≤ (highlyCompositeCount x : ℝ) ∧
        (highlyCompositeCount x : ℝ) ≤ (Real.log x) ^ C :=
  Erdos381.jsp_000315_highly_composite_growth

/-- **`JSP-000315` Full Two-Sided Power-of-Logarithm Growth Determination (`x : ℕ`, `divisors.card`):**
Direct natural-number `Nat.divisors.card` formulation of the two-sided power-of-logarithm growth of
highly composite numbers: `∃ c C : ℝ, 0 < c ∧ 1 + c ≤ C ∧ ∀ᶠ x : ℕ in atTop,
(log x)^(1 + c) ≤ Q(x) ≤ (log x)^C`. -/
theorem jsp_000315_highly_composite_growth_nat :
    ∃ c C : ℝ, 0 < c ∧ 1 + c ≤ C ∧
      ∀ᶠ x : ℕ in atTop,
        (Real.log (x : ℝ)) ^ (1 + c) ≤ (highlyCompositeCountNat x : ℝ) ∧
        (highlyCompositeCountNat x : ℝ) ≤ (Real.log (x : ℝ)) ^ C := by
  obtain ⟨c, C, hc, hC, h_ev⟩ := Erdos381.jsp_000315_highly_composite_growth
  have h_tendsto : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨c, C, hc, hC, (h_tendsto.eventually h_ev).mono ?_⟩
  intro x hx
  simpa [highlyCompositeCountNat_eq x] using hx

/-- **Negative Resolution of Erdős Problem #381 (Asymptotic `c_k * (log x)^k` Formulation):**
It is *false* that for every integer `k ≥ 1` there exists `c_k > 0` with `c_k * (log x)^k ≤ Q(x)`
eventually. -/
theorem erdos_381_neg :
    ¬ ∀ k : ℕ, 1 ≤ k →
      ∃ c_k : ℝ, 0 < c_k ∧
        ∀ᶠ x : ℝ in atTop, c_k * (Real.log x) ^ k ≤ (highlyCompositeCount x : ℝ) :=
  Erdos381.erdos_381_neg

/-- **Negative Resolution of Erdős Problem #381 (Monic `(log x)^k` Formulation, Erdős 1944, p. 130):**
It is *false* that for every integer `k ≥ 1`, `(log x)^k ≤ Q(x)` eventually. -/
theorem erdos_381_neg_monic :
    ¬ ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ x : ℝ in atTop, (Real.log x) ^ k ≤ (highlyCompositeCount x : ℝ) :=
  Erdos381.erdos_381_neg_monic

end Erdos381Challenge
