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

/-!
# Erdős Problem #381 (`JSP-000315`) — Challenge Specification

Unconditional challenge statements for [Erdős Problem #381](https://www.erdosproblems.com/381)
(`JSP-000315`, *Growth of the counting function of Ramanujan's highly composite numbers*):

> *Determine the growth of the counting function $Q(x)$ of highly composite numbers, whose divisor
> counts exceed those of all smaller positive integers.*

- **P. Erdős (1944)**, *On highly composite numbers*, J. London Math. Soc. **19**, 130–133:
  $\exists c > 0,\ \forall^\infty x,\ (\log x)^{1 + c} \le Q(x)$ (and consecutive gap bound
  $n_{i+1} \le n_i (1 + (\log n_i)^{-c})$).
- **J.-L. Nicolas (1971)**, *Répartition des nombres hautement composés de Ramanujan*, Canad. J.
  Math. **23**, 116–130:
  $\exists C > 0,\ \forall^\infty x,\ Q(x) \le (\log x)^C$ (hence resolving Erdős's 1944 question
  $\forall k \ge 1,\ Q(x) \gg_k (\log x)^k$ in the negative).

This challenge specification imports stock Mathlib exclusively (`0` project imports, `0` `sorry`s
in definitions).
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

/-- **Erdős (1944) Pointwise Consecutive Highly Composite Gap Bound:**
There exists `c > 0` such that every sufficiently large highly composite number `n` is followed by
another highly composite number `n₁` satisfying `n < n₁ ≤ n * (1 + (log n)^(-c))`. -/
theorem erdos_pointwise_next_hcn_gap :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop,
        IsHighlyComposite n →
          ∃ n₁ : ℕ, IsHighlyComposite n₁ ∧ n < n₁ ∧
            (n₁ : ℝ) ≤ (n : ℝ) * (1 + (Real.log n) ^ (-c)) := by
  sorry

/-- **Erdős (1944) Lower Bound (`[Er44]`):**
There exists an explicit constant `c > 0` such that `(log x)^(1 + c) ≤ Q(x)` for all sufficiently
large `x : ℝ`. -/
theorem erdos_1944_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (1 + c) ≤ (highlyCompositeCount x : ℝ) := by
  sorry

/-- **Nicolas (1971) Upper Bound (`[Ni71]`):**
There exists a finite constant `C > 0` such that `Q(x) ≤ (log x)^C` for all sufficiently large
`x : ℝ`. -/
theorem nicolas_1971_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in atTop, (highlyCompositeCount x : ℝ) ≤ (Real.log x) ^ C := by
  sorry

/-- **`JSP-000315` Full Two-Sided Power-of-Logarithm Growth Determination (`x : ℝ`):**
There exist real constants `0 < c` and `1 + c ≤ C` such that
`(log x)^(1 + c) ≤ Q(x) ≤ (log x)^C` for all sufficiently large `x : ℝ`. -/
theorem jsp_000315_highly_composite_growth :
    ∃ c C : ℝ, 0 < c ∧ 1 + c ≤ C ∧
      ∀ᶠ x : ℝ in atTop,
        (Real.log x) ^ (1 + c) ≤ (highlyCompositeCount x : ℝ) ∧
        (highlyCompositeCount x : ℝ) ≤ (Real.log x) ^ C := by
  sorry

/-- **`JSP-000315` Full Two-Sided Power-of-Logarithm Growth Determination (`x : ℕ`, `divisors.card`):**
Direct natural-number `Nat.divisors.card` formulation of the two-sided power-of-logarithm growth of
highly composite numbers: `∃ c C : ℝ, 0 < c ∧ 1 + c ≤ C ∧ ∀ᶠ x : ℕ in atTop,
(log x)^(1 + c) ≤ Q(x) ≤ (log x)^C`. -/
theorem jsp_000315_highly_composite_growth_nat :
    ∃ c C : ℝ, 0 < c ∧ 1 + c ≤ C ∧
      ∀ᶠ x : ℕ in atTop,
        (Real.log (x : ℝ)) ^ (1 + c) ≤ (highlyCompositeCountNat x : ℝ) ∧
        (highlyCompositeCountNat x : ℝ) ≤ (Real.log (x : ℝ)) ^ C := by
  sorry

/-- **Negative Resolution of Erdős Problem #381 (Asymptotic `c_k * (log x)^k` Formulation):**
It is *false* that for every integer `k ≥ 1` there exists `c_k > 0` with `c_k * (log x)^k ≤ Q(x)`
eventually. -/
theorem erdos_381_neg :
    ¬ ∀ k : ℕ, 1 ≤ k →
      ∃ c_k : ℝ, 0 < c_k ∧
        ∀ᶠ x : ℝ in atTop, c_k * (Real.log x) ^ k ≤ (highlyCompositeCount x : ℝ) := by
  sorry

/-- **Negative Resolution of Erdős Problem #381 (Monic `(log x)^k` Formulation, Erdős 1944, p. 130):**
It is *false* that for every integer `k ≥ 1`, `(log x)^k ≤ Q(x)` eventually. -/
theorem erdos_381_neg_monic :
    ¬ ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ x : ℝ in atTop, (Real.log x) ^ k ≤ (highlyCompositeCount x : ℝ) := by
  sorry

end Erdos381Challenge
