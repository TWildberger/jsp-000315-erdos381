module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Effective Baker-Free Irrationality Measure for `log(3/2) / log 2`

This module proves an explicit, unconditional, 100% real-variable polynomial irrationality measure
for $\theta = \frac{\log(3/2)}{\log 2}$:
$$\exists c_1 > 0,\ \forall v \ge 1,\ \forall u \in \mathbb{Z},\quad
  \left|v \frac{\log(3/2)}{\log 2} - u\right| \ge \frac{c_1}{v^6}.$$

This supplies the effective Diophantine input (replacing Baker–Feldman linear forms in logarithms)
required by Nicolas (1971), *Répartition des nombres hautement composés de Ramanujan*,
Canad. J. Math. **23**, 116–130 (Théorème 1), to truncate the candidate prime-exponent product at a
constant layer and prove $Q(x) \le (\log x)^C$.
-/

@[expose] public noncomputable section

open Finset Filter Polynomial Real
open scoped BigOperators intervalIntegral Topology

namespace Erdos381

namespace Log2Log3Aux

/-!
## 1. Padé Polynomials, Symmetry, and Valuation-Rescaling Identities in `ℤ[X]`
-/

lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, coeff_add, ih, sum_insert ha]

lemma eval₂_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (x : ℝ) :
    Polynomial.eval₂ (Int.castRingHom ℝ) x (∑ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.eval₂ (Int.castRingHom ℝ) x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, eval₂_add, ih, sum_insert ha]

/-- Unscaled degree-6 kernel polynomial `H(x) = (x-28)(x-30)(x-35)^2(x-40)(x-42)`. -/
def padeH : Polynomial ℤ :=
  (X - 28) * (X - 30) * (X - 35) ^ 2 * (X - 40) * (X - 42)

/-- Rescaled degree-6 kernel polynomial `H̃(w) = (5w-2)(7w-3)(2w-1)^2(7w-4)(5w-3)` (`x = 70w`). -/
def padeHtilde : Polynomial ℤ :=
  (5 * X - 2) * (7 * X - 3) * (2 * X - 1) ^ 2 * (7 * X - 4) * (5 * X - 3)

/-- Positive-coefficient companion `H̃(-w)` used to bound `|(H̃^(2m)).coeff j|`. -/
def padeHpos : Polynomial ℤ :=
  (5 * X + 2) * (7 * X + 3) * (2 * X + 1) ^ 2 * (7 * X + 4) * (5 * X + 3)

/-- Auxiliary rescaled polynomials witnessing `3^2 ∣ H̃(3w)`, `2^2 ∣ H̃(2w)`, and `2^3 ∣ H̃(4w)`. -/
def padeHtilde3 : Polynomial ℤ :=
  (15 * X - 2) * (7 * X - 1) * (6 * X - 1) ^ 2 * (21 * X - 4) * (5 * X - 1)

def padeHtilde2 : Polynomial ℤ :=
  (5 * X - 1) * (14 * X - 3) * (4 * X - 1) ^ 2 * (7 * X - 2) * (10 * X - 3)

def padeHtilde4 : Polynomial ℤ :=
  (10 * X - 1) * (28 * X - 3) * (8 * X - 1) ^ 2 * (7 * X - 1) * (20 * X - 3)

lemma padeHtilde_symm : padeHtilde.comp (1 - X) = padeHtilde := by
  unfold padeHtilde
  simp only [sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp, one_comp]
  ring

lemma padeH_comp_70 : padeH.comp (70 * X) = (70 : Polynomial ℤ) ^ 4 * padeHtilde := by
  unfold padeH padeHtilde
  simp only [sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp]
  ring

lemma padeHtilde_comp_3 : padeHtilde.comp (3 * X) = (3 : Polynomial ℤ) ^ 2 * padeHtilde3 := by
  unfold padeHtilde padeHtilde3
  simp only [sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp, one_comp]
  ring

lemma padeHtilde_comp_2 : padeHtilde.comp (2 * X) = (2 : Polynomial ℤ) ^ 2 * padeHtilde2 := by
  unfold padeHtilde padeHtilde2
  simp only [sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp, one_comp]
  ring

lemma padeHtilde_comp_4 : padeHtilde.comp (4 * X) = (2 : Polynomial ℤ) ^ 3 * padeHtilde4 := by
  unfold padeHtilde padeHtilde4
  simp only [sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp, one_comp]
  ring

lemma padeHtilde_comp_neg : padeHtilde.comp (-X) = padeHpos := by
  unfold padeHtilde padeHpos
  simp only [sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp, one_comp]
  ring

lemma natDegree_linear_sub_le (a b : ℤ) : (C a * X - C b).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans ?_
  simp only [natDegree_C, max_le_iff, zero_le, and_true]
  exact natDegree_mul_le.trans (by simp)

lemma padeHtilde_natDegree_le : padeHtilde.natDegree ≤ 6 := by
  have heq : padeHtilde =
      (C 5 * X - C 2) * (C 7 * X - C 3) * (C 2 * X - C 1) ^ 2 *
        (C 7 * X - C 4) * (C 5 * X - C 3) := by
    unfold padeHtilde; simp [map_ofNat]
  rw [heq]
  have h1 := natDegree_linear_sub_le 5 2
  have h2 := natDegree_linear_sub_le 7 3
  have h3 : ((C (2 : ℤ) * X - C 1) ^ 2).natDegree ≤ 2 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (natDegree_linear_sub_le 2 1))
  have h4 := natDegree_linear_sub_le 7 4
  have h5 := natDegree_linear_sub_le 5 3
  have m1 : ((C (5 : ℤ) * X - C 2) * (C 7 * X - C 3)).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by omega)
  have m2 : ((C (5 : ℤ) * X - C 2) * (C 7 * X - C 3) * (C 2 * X - C 1) ^ 2).natDegree ≤ 4 :=
    natDegree_mul_le.trans (by omega)
  have m3 : ((C (5 : ℤ) * X - C 2) * (C 7 * X - C 3) * (C 2 * X - C 1) ^ 2 *
      (C 7 * X - C 4)).natDegree ≤ 5 :=
    natDegree_mul_le.trans (by omega)
  exact natDegree_mul_le.trans (by omega)

/-- Numerator `P_m(w) = H̃(w)^(2m)` of degree `≤ 12m`. -/
def padeP (m : ℕ) : Polynomial ℤ := padeHtilde ^ (2 * m)

lemma padeP_symm (m : ℕ) : (padeP m).comp (1 - X) = padeP m := by
  unfold padeP
  rw [pow_comp, padeHtilde_symm]

lemma padeP_natDegree_le (m : ℕ) : (padeP m).natDegree ≤ 12 * m := by
  unfold padeP
  refine natDegree_pow_le.trans ?_
  have := Nat.mul_le_mul_left (2 * m) padeHtilde_natDegree_le
  omega

/-!
## 2. Bézout Partial-Fraction Splitting in `ℤ[X]`
-/

/-- Recursive Bézout multiplier `B_N(X)` satisfying
`B_N(X) * (1 - X)^(N+1) + B_N(1 - X) * X^(N+1) = 1`. -/
def bezoutB : ℕ → Polynomial ℤ
  | 0 => 1
  | N + 1 =>
      (bezoutB N) ^ 3 * (1 - X) ^ (2 * N + 1) +
        3 * (bezoutB N) ^ 2 * (bezoutB N).comp (1 - X) * X ^ (N + 1) * (1 - X) ^ N

lemma bezoutB_identity (N : ℕ) :
    bezoutB N * (1 - X) ^ (N + 1) + (bezoutB N).comp (1 - X) * X ^ (N + 1) = 1 := by
  induction N with
  | zero =>
      simp only [bezoutB, zero_add, pow_one, one_comp]
      ring
  | succ N ih =>
      have hsym : ((bezoutB N).comp (1 - X)).comp (1 - X) = bezoutB N := by
        rw [comp_assoc]
        have : (1 - X : Polynomial ℤ).comp (1 - X) = X := by
          simp only [sub_comp, one_comp, X_comp]; ring
        rw [this, comp_X]
      have hsucc : bezoutB (N + 1) =
          (bezoutB N) ^ 3 * (1 - X) ^ (2 * N + 1) +
            3 * (bezoutB N) ^ 2 * (bezoutB N).comp (1 - X) * X ^ (N + 1) * (1 - X) ^ N := rfl
      have hcomp : (bezoutB (N + 1)).comp (1 - X) =
          ((bezoutB N).comp (1 - X)) ^ 3 * X ^ (2 * N + 1) +
            3 * ((bezoutB N).comp (1 - X)) ^ 2 * bezoutB N * (1 - X) ^ (N + 1) * X ^ N := by
        rw [hsucc]
        simp only [add_comp, mul_comp, pow_comp, sub_comp, one_comp, X_comp, ofNat_comp, hsym]
        ring
      rw [hcomp, hsucc]
      calc
        ((bezoutB N) ^ 3 * (1 - X) ^ (2 * N + 1) +
            3 * (bezoutB N) ^ 2 * (bezoutB N).comp (1 - X) * X ^ (N + 1) * (1 - X) ^ N) *
              (1 - X) ^ (N + 1 + 1) +
          (((bezoutB N).comp (1 - X)) ^ 3 * X ^ (2 * N + 1) +
            3 * ((bezoutB N).comp (1 - X)) ^ 2 * bezoutB N * (1 - X) ^ (N + 1) * X ^ N) *
              X ^ (N + 1 + 1)
          = (bezoutB N * (1 - X) ^ (N + 1) + (bezoutB N).comp (1 - X) * X ^ (N + 1)) ^ 3 := by
              ring
        _ = 1 ^ 3 := by rw [ih]
        _ = 1 := by norm_num

def polyLow (N : ℕ) (R : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ range (N + 1), C (R.coeff j) * X ^ j

def polyHigh (N : ℕ) (R : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ range (R.natDegree + 1), C (R.coeff (N + 1 + k)) * X ^ k

lemma poly_eq_low_add_high (N : ℕ) (R : Polynomial ℤ) :
    R = polyLow N R + X ^ (N + 1) * polyHigh N R := by
  have hbound : R.natDegree < (N + 1) + (R.natDegree + 1) := by omega
  conv_lhs => rw [R.as_sum_range_C_mul_X_pow' hbound, sum_range_add]
  unfold polyLow polyHigh
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [pow_add]
  ring

def padeR (m : ℕ) : Polynomial ℤ := padeP m * bezoutB (4 * m)

def padeC (m j : ℕ) : ℤ := (padeR m).coeff j

def padeQ (m : ℕ) : Polynomial ℤ :=
  polyHigh (4 * m) (padeR m) + (polyHigh (4 * m) (padeR m)).comp (1 - X)

/-- Master partial-fraction decomposition of `padeP m` in `ℤ[X]`. -/
lemma padeP_eq_partial_fraction (m : ℕ) :
    padeP m = padeQ m * (X ^ (4 * m + 1) * (1 - X) ^ (4 * m + 1)) +
      ∑ j ∈ range (4 * m + 1),
        C (padeC m j) * (X ^ j * (1 - X) ^ (4 * m + 1) + (1 - X) ^ j * X ^ (4 * m + 1)) := by
  have h1 : padeP m = padeR m * (1 - X) ^ (4 * m + 1) +
      (padeR m).comp (1 - X) * X ^ (4 * m + 1) := by
    calc
      padeP m = padeP m * 1 := (mul_one _).symm
      _ = padeP m * (bezoutB (4 * m) * (1 - X) ^ (4 * m + 1) +
            (bezoutB (4 * m)).comp (1 - X) * X ^ (4 * m + 1)) := by rw [bezoutB_identity]
      _ = padeR m * (1 - X) ^ (4 * m + 1) +
            (padeP m).comp (1 - X) * (bezoutB (4 * m)).comp (1 - X) * X ^ (4 * m + 1) := by
          rw [padeP_symm]; unfold padeR; ring
      _ = padeR m * (1 - X) ^ (4 * m + 1) + (padeR m).comp (1 - X) * X ^ (4 * m + 1) := by
          unfold padeR; rw [mul_comp]
  have hR := poly_eq_low_add_high (4 * m) (padeR m)
  have hR_comp : (padeR m).comp (1 - X) =
      (polyLow (4 * m) (padeR m)).comp (1 - X) +
        (1 - X) ^ (4 * m + 1) * (polyHigh (4 * m) (padeR m)).comp (1 - X) := by
    conv_lhs => rw [hR]
    simp only [add_comp, mul_comp, pow_comp, X_comp]
  have halg : padeP m = padeQ m * (X ^ (4 * m + 1) * (1 - X) ^ (4 * m + 1)) +
      (polyLow (4 * m) (padeR m) * (1 - X) ^ (4 * m + 1) +
        (polyLow (4 * m) (padeR m)).comp (1 - X) * X ^ (4 * m + 1)) := by
    rw [h1, hR_comp]
    nth_rw 1 [hR]
    unfold padeQ
    ring
  have hsum : polyLow (4 * m) (padeR m) * (1 - X) ^ (4 * m + 1) +
      (polyLow (4 * m) (padeR m)).comp (1 - X) * X ^ (4 * m + 1) =
      ∑ j ∈ range (4 * m + 1),
        C (padeC m j) * (X ^ j * (1 - X) ^ (4 * m + 1) + (1 - X) ^ j * X ^ (4 * m + 1)) := by
    unfold polyLow padeC
    rw [Polynomial.sum_comp, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [mul_comp, pow_comp, C_comp, X_comp]
    ring
  rw [halg, hsum]

lemma natDegree_one_sub_X_pow (k : ℕ) : ((1 - X : Polynomial ℤ) ^ k).natDegree ≤ k := by
  refine natDegree_pow_le.trans ?_
  have h1 : (1 - X : Polynomial ℤ).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    simp
  simpa using Nat.mul_le_mul_left k h1

lemma natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (B : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ B) : (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [sum_insert ha]
      refine (natDegree_add_le _ _).trans ?_
      rw [max_le_iff]
      exact ⟨h a (mem_insert_self a s), ih fun i hi ↦ h i (mem_insert_of_mem hi)⟩

lemma pade_low_sum_natDegree_le (m : ℕ) :
    (∑ j ∈ range (4 * m + 1),
      C (padeC m j) * (X ^ j * (1 - X) ^ (4 * m + 1) +
        (1 - X) ^ j * X ^ (4 * m + 1))).natDegree ≤ 8 * m + 1 := by
  refine natDegree_sum_le_of_forall _ _ _ fun j hj ↦ ?_
  rw [mem_range] at hj
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_add_le _ _).trans ?_
  rw [max_le_iff]
  constructor
  · refine natDegree_mul_le.trans ?_
    have hX : (X ^ j : Polynomial ℤ).natDegree ≤ j := natDegree_X_pow_le j
    have h1X := natDegree_one_sub_X_pow (4 * m + 1)
    omega
  · refine natDegree_mul_le.trans ?_
    have h1X := natDegree_one_sub_X_pow j
    have hX : (X ^ (4 * m + 1) : Polynomial ℤ).natDegree ≤ 4 * m + 1 :=
      natDegree_X_pow_le (4 * m + 1)
    omega

lemma neg_one_pow_four_mul_add_one (m : ℕ) : (-1 : Polynomial ℤ) ^ (4 * m + 1) = -1 := by
  rw [pow_add, pow_one, pow_mul]
  have : (-1 : Polynomial ℤ) ^ 4 = 1 := by norm_num
  rw [this, one_pow, one_mul]

lemma denom_poly_ne_zero (m : ℕ) :
    (X ^ (4 * m + 1) * (1 - X) ^ (4 * m + 1) : Polynomial ℤ) ≠ 0 := by
  apply mul_ne_zero
  · exact pow_ne_zero _ X_ne_zero
  · apply pow_ne_zero
    intro h
    have := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 0) h
    simp at this

lemma one_sub_X_pow_natDegree (m : ℕ) :
    ((1 - X : Polynomial ℤ) ^ (4 * m + 1)).natDegree = 4 * m + 1 := by
  have h1 : (1 - X : Polynomial ℤ) = -(X - C 1) := by simp
  have hmonic : (X - C (1 : ℤ)).Monic := monic_X_sub_C 1
  rw [h1, neg_pow, neg_one_pow_four_mul_add_one, neg_one_mul, natDegree_neg,
    hmonic.natDegree_pow, natDegree_X_sub_C, mul_one]

lemma denom_poly_natDegree (m : ℕ) :
    (X ^ (4 * m + 1) * (1 - X) ^ (4 * m + 1) : Polynomial ℤ).natDegree = 8 * m + 2 := by
  have hXne : (X ^ (4 * m + 1) : Polynomial ℤ) ≠ 0 := pow_ne_zero _ X_ne_zero
  have h1ne : ((1 - X : Polynomial ℤ) ^ (4 * m + 1)) ≠ 0 := by
    intro h0
    exact denom_poly_ne_zero m (by rw [h0, mul_zero])
  rw [natDegree_mul hXne h1ne, natDegree_X_pow, one_sub_X_pow_natDegree]
  omega

lemma padeQ_natDegree_le (m : ℕ) (hm : 1 ≤ m) : (padeQ m).natDegree ≤ 4 * m - 2 := by
  by_cases hQ : padeQ m = 0
  · simp [hQ]
  · have hid : padeQ m * (X ^ (4 * m + 1) * (1 - X) ^ (4 * m + 1)) =
        padeP m - ∑ j ∈ range (4 * m + 1),
          C (padeC m j) * (X ^ j * (1 - X) ^ (4 * m + 1) + (1 - X) ^ j * X ^ (4 * m + 1)) := by
      have := padeP_eq_partial_fraction m
      linear_combination -this
    have hrhs : (padeP m - ∑ j ∈ range (4 * m + 1),
        C (padeC m j) * (X ^ j * (1 - X) ^ (4 * m + 1) +
          (1 - X) ^ j * X ^ (4 * m + 1))).natDegree ≤ 12 * m := by
      refine (natDegree_sub_le _ _).trans ?_
      rw [max_le_iff]
      exact ⟨padeP_natDegree_le m, (pade_low_sum_natDegree_le m).trans (by omega)⟩
    have hlhs : (padeQ m * (X ^ (4 * m + 1) * (1 - X) ^ (4 * m + 1))).natDegree =
        (padeQ m).natDegree + (8 * m + 2) := by
      rw [natDegree_mul hQ (denom_poly_ne_zero m), denom_poly_natDegree]
    rw [hid] at hlhs
    omega

/-!
## 3. Exact Integer Divisibility of `padeC` & `padeQ` and Upper Bound on `|padeC m (4 * m)|`
-/

lemma coeff_comp_C_mul_X (P : Polynomial ℤ) (a : ℤ) (j : ℕ) :
    (P.comp (C a * X)).coeff j = P.coeff j * a ^ j := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.sum_comp, mul_comp, pow_comp, C_comp, X_comp, mul_pow]
  have hrew : ∀ i : ℕ, C (P.coeff i) * ((C a) ^ i * X ^ i) = C (P.coeff i * a ^ i) * X ^ i := by
    intro i
    rw [← mul_assoc, ← C_pow, ← C_mul]
  simp_rw [hrew]
  rw [coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split_ifs with hj
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

lemma padeP_coeff_dvd_70 (m j : ℕ) :
    (70 : ℤ) ^ j ∣ (padeP m).coeff (8 * m + j) := by
  have hcomp : (padeH ^ (2 * m)).comp (C 70 * X) = C ((70 : ℤ) ^ (8 * m)) * padeP m := by
    unfold padeP
    rw [pow_comp]
    have h70 : (70 * X : Polynomial ℤ) = C 70 * X := by simp
    rw [← h70, padeH_comp_70, mul_pow, ← pow_mul]
    have : 4 * (2 * m) = 8 * m := by omega
    rw [this]; simp [map_pow]
  have hc := congr_arg (fun p : Polynomial ℤ ↦ p.coeff (8 * m + j)) hcomp
  rw [coeff_comp_C_mul_X, coeff_C_mul] at hc
  have hpow : (70 : ℤ) ^ (8 * m + j) = (70 : ℤ) ^ (8 * m) * (70 : ℤ) ^ j := pow_add _ _ _
  rw [hpow] at hc
  have heq : (70 : ℤ) ^ (8 * m) * (padeP m).coeff (8 * m + j) =
      (70 : ℤ) ^ (8 * m) * ((70 : ℤ) ^ j * (padeH ^ (2 * m)).coeff (8 * m + j)) := by
    linarith
  have hne : (70 : ℤ) ^ (8 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ⟨(padeH ^ (2 * m)).coeff (8 * m + j), mul_left_cancel₀ hne heq⟩

lemma padeP_coeff_dvd_3 (m j : ℕ) (hj : j ≤ 4 * m) :
    (3 : ℤ) ^ (4 * m - j) ∣ (padeP m).coeff j := by
  have hcomp : (padeP m).comp (C 3 * X) = C ((3 : ℤ) ^ (4 * m)) * padeHtilde3 ^ (2 * m) := by
    unfold padeP
    rw [pow_comp]
    have h3 : (3 * X : Polynomial ℤ) = C 3 * X := by simp
    rw [← h3, padeHtilde_comp_3, mul_pow, ← pow_mul]
    have : 2 * (2 * m) = 4 * m := by omega
    rw [this]; simp [map_pow]
  have hc := congr_arg (fun p : Polynomial ℤ ↦ p.coeff j) hcomp
  rw [coeff_comp_C_mul_X, coeff_C_mul] at hc
  have hpow : (3 : ℤ) ^ (4 * m) = (3 : ℤ) ^ j * (3 : ℤ) ^ (4 * m - j) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow] at hc
  have heq : (3 : ℤ) ^ j * (padeP m).coeff j =
      (3 : ℤ) ^ j * ((3 : ℤ) ^ (4 * m - j) * (padeHtilde3 ^ (2 * m)).coeff j) := by
    linarith
  exact ⟨(padeHtilde3 ^ (2 * m)).coeff j, mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) heq⟩

lemma padeP_coeff_dvd_2 (m j : ℕ) (hj : j ≤ 4 * m) :
    (2 : ℤ) ^ (4 * m - j) ∣ (padeP m).coeff j := by
  have hcomp : (padeP m).comp (C 2 * X) = C ((2 : ℤ) ^ (4 * m)) * padeHtilde2 ^ (2 * m) := by
    unfold padeP
    rw [pow_comp]
    have h2 : (2 * X : Polynomial ℤ) = C 2 * X := by simp
    rw [← h2, padeHtilde_comp_2, mul_pow, ← pow_mul]
    have : 2 * (2 * m) = 4 * m := by omega
    rw [this]; simp [map_pow]
  have hc := congr_arg (fun p : Polynomial ℤ ↦ p.coeff j) hcomp
  rw [coeff_comp_C_mul_X, coeff_C_mul] at hc
  have hpow : (2 : ℤ) ^ (4 * m) = (2 : ℤ) ^ j * (2 : ℤ) ^ (4 * m - j) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow] at hc
  have heq : (2 : ℤ) ^ j * (padeP m).coeff j =
      (2 : ℤ) ^ j * ((2 : ℤ) ^ (4 * m - j) * (padeHtilde2 ^ (2 * m)).coeff j) := by
    linarith
  exact ⟨(padeHtilde2 ^ (2 * m)).coeff j, mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) heq⟩

lemma padeP_coeff_dvd_2_double (m j : ℕ) (hj : j ≤ 3 * m) :
    (2 : ℤ) ^ (6 * m - 2 * j) ∣ (padeP m).coeff j := by
  have hcomp : (padeP m).comp (C 4 * X) = C ((2 : ℤ) ^ (6 * m)) * padeHtilde4 ^ (2 * m) := by
    unfold padeP
    rw [pow_comp]
    have h4 : (4 * X : Polynomial ℤ) = C 4 * X := by simp
    rw [← h4, padeHtilde_comp_4, mul_pow, ← pow_mul]
    have : 3 * (2 * m) = 6 * m := by omega
    rw [this]; simp [map_pow]
  have hc := congr_arg (fun p : Polynomial ℤ ↦ p.coeff j) hcomp
  rw [coeff_comp_C_mul_X, coeff_C_mul] at hc
  have h4pow : (4 : ℤ) ^ j = (2 : ℤ) ^ (2 * j) := by
    have : (4 : ℤ) = 2 ^ 2 := by norm_num
    rw [this, ← pow_mul]
  have hpow : (2 : ℤ) ^ (6 * m) = (2 : ℤ) ^ (2 * j) * (2 : ℤ) ^ (6 * m - 2 * j) := by
    rw [← pow_add]; congr 1; omega
  rw [h4pow, hpow] at hc
  have heq : (2 : ℤ) ^ (2 * j) * (padeP m).coeff j =
      (2 : ℤ) ^ (2 * j) * ((2 : ℤ) ^ (6 * m - 2 * j) * (padeHtilde4 ^ (2 * m)).coeff j) := by
    linarith
  exact ⟨(padeHtilde4 ^ (2 * m)).coeff j, mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) heq⟩

lemma padeR_mul_one_sub_coeff (m j : ℕ) (hj : j ≤ 4 * m) :
    (padeR m * (1 - X) ^ (4 * m + 1)).coeff j = (padeP m).coeff j := by
  have h1 : padeP m = padeR m * (1 - X) ^ (4 * m + 1) +
      (padeR m).comp (1 - X) * X ^ (4 * m + 1) := by
    calc
      padeP m = padeP m * 1 := (mul_one _).symm
      _ = padeP m * (bezoutB (4 * m) * (1 - X) ^ (4 * m + 1) +
            (bezoutB (4 * m)).comp (1 - X) * X ^ (4 * m + 1)) := by rw [bezoutB_identity]
      _ = padeR m * (1 - X) ^ (4 * m + 1) +
            (padeP m).comp (1 - X) * (bezoutB (4 * m)).comp (1 - X) * X ^ (4 * m + 1) := by
          rw [padeP_symm]; unfold padeR; ring
      _ = padeR m * (1 - X) ^ (4 * m + 1) + (padeR m).comp (1 - X) * X ^ (4 * m + 1) := by
          unfold padeR; rw [mul_comp]
  have hc := congr_arg (fun p : Polynomial ℤ ↦ p.coeff j) h1
  rw [coeff_add] at hc
  have hzero : ((padeR m).comp (1 - X) * X ^ (4 * m + 1)).coeff j = 0 := by
    rw [coeff_mul_X_pow']
    split_ifs with hle
    · omega
    · rfl
  linarith

lemma dvd_coeff_of_mul_const_one {R S : Polynomial ℤ} (hS0 : S.coeff 0 = 1)
    (p : ℤ) (A b M : ℕ) (_hAB : b * M ≤ A)
    (hRS : ∀ j ≤ M, p ^ (A - b * j) ∣ (R * S).coeff j) :
    ∀ j ≤ M, p ^ (A - b * j) ∣ R.coeff j := by
  have hS : S = 1 + X * polyHigh 0 S := by
    have := poly_eq_low_add_high 0 S
    unfold polyLow at this
    simp [hS0] at this
    exact this
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hjM
      have hmul : (R * S).coeff j = R.coeff j + ((R * polyHigh 0 S) * X).coeff j := by
        conv_lhs => rw [hS]
        have : R * (1 + X * polyHigh 0 S) = R + (R * polyHigh 0 S) * X := by ring
        rw [this, coeff_add]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [coeff_mul_X_zero, add_zero] at hmul
        simpa [hmul] using hRS 0 hjM
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
        rw [coeff_mul_X] at hmul
        have hsum_dvd : p ^ (A - b * (j' + 1)) ∣ (R * polyHigh 0 S).coeff j' := by
          rw [coeff_mul]
          refine Finset.dvd_sum fun xy hxy ↦ ?_
          rw [Finset.mem_antidiagonal] at hxy
          have hx_lt : xy.1 < j' + 1 := by omega
          have hx_le : xy.1 ≤ M := by omega
          have hpow_le : A - b * (j' + 1) ≤ A - b * xy.1 := by
            have : b * xy.1 ≤ b * (j' + 1) := Nat.mul_le_mul_left b hx_lt.le
            omega
          have hd1 : p ^ (A - b * (j' + 1)) ∣ p ^ (A - b * xy.1) :=
            pow_dvd_pow p hpow_le
          exact (hd1.trans (ih xy.1 hx_lt hx_le)).mul_right _
        have htot := hRS (j' + 1) hjM
        rw [hmul] at htot
        have : R.coeff (j' + 1) =
            (R.coeff (j' + 1) + (R * polyHigh 0 S).coeff j') - (R * polyHigh 0 S).coeff j' := by
          ring
        rw [this]
        exact dvd_sub htot hsum_dvd

lemma one_sub_X_pow_coeff_zero (k : ℕ) : ((1 - X : Polynomial ℤ) ^ k).coeff 0 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, mul_sub, mul_one, coeff_sub, ih, coeff_mul_X_zero, sub_zero]

lemma three_pow_dvd_padeC (m j : ℕ) (hj : j ≤ 4 * m) :
    (3 : ℤ) ^ (4 * m - j) ∣ padeC m j := by
  have h := dvd_coeff_of_mul_const_one (R := padeR m) (S := (1 - X) ^ (4 * m + 1))
    (one_sub_X_pow_coeff_zero _) 3 (4 * m) 1 (4 * m) (by omega)
    (fun i hi ↦ by simpa [padeR_mul_one_sub_coeff m i hi] using padeP_coeff_dvd_3 m i hi)
  simpa [padeC] using h j hj

lemma two_pow_dvd_padeC (m j : ℕ) (hj : j ≤ 4 * m) :
    (2 : ℤ) ^ (4 * m - j) ∣ padeC m j := by
  have h := dvd_coeff_of_mul_const_one (R := padeR m) (S := (1 - X) ^ (4 * m + 1))
    (one_sub_X_pow_coeff_zero _) 2 (4 * m) 1 (4 * m) (by omega)
    (fun i hi ↦ by simpa [padeR_mul_one_sub_coeff m i hi] using padeP_coeff_dvd_2 m i hi)
  simpa [padeC] using h j hj

lemma two_pow_double_dvd_padeC (m j : ℕ) (hj : j ≤ 3 * m) :
    (2 : ℤ) ^ (6 * m - 2 * j) ∣ padeC m j := by
  have h := dvd_coeff_of_mul_const_one (R := padeR m) (S := (1 - X) ^ (4 * m + 1))
    (one_sub_X_pow_coeff_zero _) 2 (6 * m) 2 (3 * m) (by omega)
    (fun i hi ↦ by
      have hi4 : i ≤ 4 * m := by omega
      simpa [padeR_mul_one_sub_coeff m i hi4] using padeP_coeff_dvd_2_double m i hi)
  simpa [padeC] using h j hj

lemma seventy_pow_dvd_padeQ (m : ℕ) (hm : 1 ≤ m) :
    ∀ d : ℕ, (70 : ℤ) ^ (d + 2) ∣ (padeQ m).coeff d := by
  set V : Polynomial ℤ := (1 - X) ^ (4 * m + 1) + X ^ (4 * m + 1) with hV_def
  have hV_coeff_top : V.coeff (4 * m + 1) = 0 := by
    rw [hV_def, coeff_add, coeff_X_pow_self]
    have h1 : (1 - X : Polynomial ℤ) = -(X - C 1) := by simp
    have hmonic : (X - C (1 : ℤ)).Monic := monic_X_sub_C 1
    have hlead : ((1 - X : Polynomial ℤ) ^ (4 * m + 1)).coeff (4 * m + 1) = -1 := by
      rw [h1, neg_pow, neg_one_pow_four_mul_add_one, neg_one_mul, coeff_neg]
      have hdeg : ((X - C (1 : ℤ)) ^ (4 * m + 1)).natDegree = 4 * m + 1 := by
        rw [hmonic.natDegree_pow, natDegree_X_sub_C, mul_one]
      have hlc : ((X - C (1 : ℤ)) ^ (4 * m + 1)).coeff (4 * m + 1) = 1 := by
        have := (hmonic.pow (4 * m + 1)).leadingCoeff
        rw [Polynomial.leadingCoeff, hdeg] at this
        exact this
      rw [hlc]
    rw [hlead]; norm_num
  have hV_zero : ∀ k > 4 * m, V.coeff k = 0 := by
    intro k hk
    rcases eq_or_lt_of_le (show 4 * m + 1 ≤ k by omega) with rfl | hgt
    · exact hV_coeff_top
    · rw [hV_def, coeff_add]
      have z1 : ((1 - X : Polynomial ℤ) ^ (4 * m + 1)).coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [one_sub_X_pow_natDegree]; exact hgt)
      have z2 : (X ^ (4 * m + 1) : Polynomial ℤ).coeff k = 0 := by
        rw [coeff_X_pow]
        split_ifs <;> omega
      rw [z1, z2, add_zero]
  suffices hmain : ∀ k : ℕ, ∀ d : ℕ, 4 * m - d ≤ k → (70 : ℤ) ^ (d + 2) ∣ (padeQ m).coeff d by
    intro d
    exact hmain (4 * m - d) d le_rfl
  intro k
  induction k with
  | zero =>
      intro d hd
      have hgt : (padeQ m).natDegree < d := by
        have := padeQ_natDegree_le m hm
        omega
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      exact dvd_zero _
  | succ k ih =>
      intro d hd
      by_cases hge : 4 * m ≤ d
      · have hgt : (padeQ m).natDegree < d := by
          have := padeQ_natDegree_le m hm
          omega
        rw [coeff_eq_zero_of_natDegree_lt hgt]
        exact dvd_zero _
      · have hd_lt : d < 4 * m := by omega
        have hP := congr_arg (fun p : Polynomial ℤ ↦ p.coeff (8 * m + 2 + d))
          (padeP_eq_partial_fraction m)
        rw [coeff_add] at hP
        have hlow0 : (∑ j ∈ range (4 * m + 1),
            C (padeC m j) * (X ^ j * (1 - X) ^ (4 * m + 1) +
              (1 - X) ^ j * X ^ (4 * m + 1))).coeff (8 * m + 2 + d) = 0 :=
          coeff_eq_zero_of_natDegree_lt ((pade_low_sum_natDegree_le m).trans_lt (by omega))
        rw [hlow0, add_zero] at hP
        have hshift : (padeQ m * (X ^ (4 * m + 1) * (1 - X) ^ (4 * m + 1))).coeff (8 * m + 2 + d) =
            (padeQ m * (1 - X) ^ (4 * m + 1)).coeff (4 * m + 1 + d) := by
          have : padeQ m * (X ^ (4 * m + 1) * (1 - X) ^ (4 * m + 1)) =
              (padeQ m * (1 - X) ^ (4 * m + 1)) * X ^ (4 * m + 1) := by ring
          rw [this, show 8 * m + 2 + d = (4 * m + 1 + d) + (4 * m + 1) by omega,
            coeff_mul_X_pow]
        rw [hshift] at hP
        have hsplit1 : (1 - X : Polynomial ℤ) ^ (4 * m + 1) = V - X ^ (4 * m + 1) := by
          rw [hV_def]; ring
        rw [hsplit1, mul_sub, coeff_sub] at hP
        have hXshift : (padeQ m * X ^ (4 * m + 1)).coeff (4 * m + 1 + d) = (padeQ m).coeff d := by
          rw [show 4 * m + 1 + d = d + (4 * m + 1) by omega, coeff_mul_X_pow]
        rw [hXshift] at hP
        have hQV_dvd : (70 : ℤ) ^ (d + 2) ∣ (padeQ m * V).coeff (4 * m + 1 + d) := by
          rw [coeff_mul]
          refine Finset.dvd_sum fun xy hxy ↦ ?_
          rw [Finset.mem_antidiagonal] at hxy
          by_cases hy : 4 * m < xy.2
          · rw [hV_zero xy.2 hy, mul_zero]
            exact dvd_zero _
          · have hx_gt : d < xy.1 := by omega
            have hd1 : (70 : ℤ) ^ (d + 2) ∣ (70 : ℤ) ^ (xy.1 + 2) :=
              pow_dvd_pow 70 (by omega)
            have hd2 : (70 : ℤ) ^ (xy.1 + 2) ∣ (padeQ m).coeff xy.1 :=
              ih xy.1 (by omega)
            exact (hd1.trans hd2).mul_right _
        have hP_dvd : (70 : ℤ) ^ (d + 2) ∣ (padeP m).coeff (8 * m + 2 + d) := by
          simpa [show 8 * m + 2 + d = 8 * m + (d + 2) by omega] using
            padeP_coeff_dvd_70 m (d + 2)
        have hEq : (padeQ m).coeff d =
            (padeQ m * V).coeff (4 * m + 1 + d) - (padeP m).coeff (8 * m + 2 + d) := by
          linarith
        rw [hEq]
        exact dvd_sub hQV_dvd hP_dvd

/-- Truncated negative-binomial polynomial `∑_{s=0}^N binom(K + s, s) X^s`. -/
def negBinomPoly (N K : ℕ) : Polynomial ℤ :=
  ∑ s ∈ range (N + 1), C (Nat.choose (K + s) s : ℤ) * X ^ s

lemma one_sub_X_mul_negBinomPoly_zero (N : ℕ) :
    (1 - X) * negBinomPoly N 0 = 1 - X ^ (N + 1) := by
  induction N with
  | zero =>
      simp [negBinomPoly]
  | succ N ih =>
      have hrec : negBinomPoly (N + 1) 0 = negBinomPoly N 0 + X ^ (N + 1) := by
        unfold negBinomPoly
        rw [sum_range_succ]
        simp
      rw [hrec, mul_add, ih]
      ring

lemma one_sub_X_mul_negBinomPoly_succ (N K : ℕ) :
    (1 - X) * negBinomPoly N (K + 1) =
      negBinomPoly N K - C (Nat.choose (K + 1 + N) N : ℤ) * X ^ (N + 1) := by
  unfold negBinomPoly
  rw [sub_mul, one_mul, mul_sum]
  have hshift : ∑ x ∈ range (N + 1), X * (C (Nat.choose (K + 1 + x) x : ℤ) * X ^ x) =
      (∑ x ∈ range N, C (Nat.choose (K + 1 + x) x : ℤ) * X ^ (x + 1)) +
        C (Nat.choose (K + 1 + N) N : ℤ) * X ^ (N + 1) := by
    rw [sum_range_succ]
    congr 1
    · refine sum_congr rfl fun x _ ↦ ?_; rw [pow_succ]; ring
    · rw [pow_succ]; ring
  rw [hshift]
  have h1 : ∑ s ∈ range (N + 1), C (Nat.choose (K + 1 + s) s : ℤ) * X ^ s =
      1 + ∑ x ∈ range N, C (Nat.choose (K + 1 + (x + 1)) (x + 1) : ℤ) * X ^ (x + 1) := by
    rw [sum_range_succ']
    simp [add_comm]
  have h2 : ∑ s ∈ range (N + 1), C (Nat.choose (K + s) s : ℤ) * X ^ s =
      1 + ∑ x ∈ range N, C (Nat.choose (K + (x + 1)) (x + 1) : ℤ) * X ^ (x + 1) := by
    rw [sum_range_succ']
    simp [add_comm]
  rw [h1, h2]
  suffices hdiff :
      (∑ x ∈ range N, C (Nat.choose (K + 1 + (x + 1)) (x + 1) : ℤ) * X ^ (x + 1)) -
        (∑ x ∈ range N, C (Nat.choose (K + 1 + x) x : ℤ) * X ^ (x + 1)) =
      ∑ x ∈ range N, C (Nat.choose (K + (x + 1)) (x + 1) : ℤ) * X ^ (x + 1) by
    linear_combination hdiff
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  have hch : Nat.choose (K + 1 + (x + 1)) (x + 1) =
      Nat.choose (K + 1 + x) x + Nat.choose (K + (x + 1)) (x + 1) := by
    have : K + 1 + (x + 1) = (K + 1 + x) + 1 := by omega
    have h2' : K + (x + 1) = K + 1 + x := by omega
    rw [this, h2', Nat.choose_succ_succ]
  rw [hch, Nat.cast_add, map_add]
  ring

lemma one_sub_X_pow_mul_negBinomPoly (N L : ℕ) :
    ∃ W : Polynomial ℤ, (1 - X) ^ (L + 1) * negBinomPoly N L = 1 - X ^ (N + 1) * W := by
  induction L with
  | zero =>
      exact ⟨1, by simpa using one_sub_X_mul_negBinomPoly_zero N⟩
  | succ L ih =>
      obtain ⟨W, hW⟩ := ih
      refine ⟨W + (1 - X) ^ (L + 1) * C (Nat.choose (L + 1 + N) N : ℤ), ?_⟩
      calc
        (1 - X) ^ (L + 1 + 1) * negBinomPoly N (L + 1)
          = (1 - X) ^ (L + 1) * ((1 - X) * negBinomPoly N (L + 1)) := by rw [pow_succ]; ring
        _ = (1 - X) ^ (L + 1) *
              (negBinomPoly N L - C (Nat.choose (L + 1 + N) N : ℤ) * X ^ (N + 1)) := by
            rw [one_sub_X_mul_negBinomPoly_succ]
        _ = (1 - X) ^ (L + 1) * negBinomPoly N L -
              X ^ (N + 1) * ((1 - X) ^ (L + 1) * C (Nat.choose (L + 1 + N) N : ℤ)) := by ring
        _ = 1 - X ^ (N + 1) * (W + (1 - X) ^ (L + 1) * C (Nat.choose (L + 1 + N) N : ℤ)) := by
            rw [hW]; ring

lemma padeC_top_eq_sum (m : ℕ) :
    padeC m (4 * m) =
      ∑ r ∈ range (4 * m + 1),
        (padeP m).coeff r * (Nat.choose (4 * m + (4 * m - r)) (4 * m - r) : ℤ) := by
  obtain ⟨W, hW⟩ := one_sub_X_pow_mul_negBinomPoly (4 * m) (4 * m)
  have hmul : padeR m * ((1 - X) ^ (4 * m + 1) * negBinomPoly (4 * m) (4 * m)) =
      padeR m - padeR m * W * X ^ (4 * m + 1) := by
    rw [hW]; ring
  have hlhs := congr_arg (fun p : Polynomial ℤ ↦ p.coeff (4 * m)) hmul
  rw [coeff_sub] at hlhs
  have hz : (padeR m * W * X ^ (4 * m + 1)).coeff (4 * m) = 0 := by
    rw [coeff_mul_X_pow']; simp
  rw [hz, sub_zero, ← mul_assoc] at hlhs
  change ((padeR m * (1 - X) ^ (4 * m + 1)) * negBinomPoly (4 * m) (4 * m)).coeff (4 * m) =
    padeC m (4 * m) at hlhs
  rw [← hlhs, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [mem_range_succ_iff] at hr
  rw [padeR_mul_one_sub_coeff m r hr]
  congr 1
  unfold negBinomPoly
  rw [coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split_ifs with hlt
  · rfl
  · omega

def NonnegCoeffs (P : Polynomial ℤ) : Prop := ∀ n : ℕ, 0 ≤ P.coeff n

lemma nonnegCoeffs_mul {P Q : Polynomial ℤ} (hP : NonnegCoeffs P) (hQ : NonnegCoeffs Q) :
    NonnegCoeffs (P * Q) := fun n ↦ by
  rw [coeff_mul]
  exact sum_nonneg fun xy _ ↦ mul_nonneg (hP xy.1) (hQ xy.2)

lemma nonnegCoeffs_pow {P : Polynomial ℤ} (hP : NonnegCoeffs P) (k : ℕ) :
    NonnegCoeffs (P ^ k) := by
  induction k with
  | zero =>
      intro n; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
      rw [pow_succ]; exact nonnegCoeffs_mul ih hP

lemma nonnegCoeffs_linear (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    NonnegCoeffs (C a * X + C b) := by
  intro n
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C, mul_ite, mul_one, mul_zero]
  split_ifs <;> linarith

lemma nonnegCoeffs_padeHpos : NonnegCoeffs padeHpos := by
  have heq : padeHpos =
      (C 5 * X + C 2) * (C 7 * X + C 3) * (C 2 * X + C 1) ^ 2 *
        (C 7 * X + C 4) * (C 5 * X + C 3) := by
    unfold padeHpos; simp [map_ofNat]
  rw [heq]
  exact nonnegCoeffs_mul
    (nonnegCoeffs_mul
      (nonnegCoeffs_mul
        (nonnegCoeffs_mul
          (nonnegCoeffs_linear 5 2 (by norm_num) (by norm_num))
          (nonnegCoeffs_linear 7 3 (by norm_num) (by norm_num)))
        (nonnegCoeffs_pow (nonnegCoeffs_linear 2 1 (by norm_num) (by norm_num)) 2))
      (nonnegCoeffs_linear 7 4 (by norm_num) (by norm_num)))
    (nonnegCoeffs_linear 5 3 (by norm_num) (by norm_num))

lemma abs_padeP_coeff_eq (m r : ℕ) :
    |(padeP m).coeff r| = (padeHpos ^ (2 * m)).coeff r := by
  have hcomp : (padeP m).comp (C (-1) * X) = padeHpos ^ (2 * m) := by
    unfold padeP
    rw [pow_comp]
    have : (C (-1) * X : Polynomial ℤ) = -X := by simp
    rw [this, padeHtilde_comp_neg]
  have hc := congr_arg (fun p : Polynomial ℤ ↦ p.coeff r) hcomp
  rw [coeff_comp_C_mul_X] at hc
  have hnn : 0 ≤ (padeHpos ^ (2 * m)).coeff r :=
    nonnegCoeffs_pow nonnegCoeffs_padeHpos (2 * m) r
  have habs := congr_arg abs hc
  rw [abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg hnn] at habs
  exact habs

lemma eval₂_negBinomPoly_eq (N K : ℕ) (x : ℝ) :
    Polynomial.eval₂ (Int.castRingHom ℝ) x (negBinomPoly N K) =
      ∑ s ∈ range (N + 1), (Nat.choose (K + s) s : ℝ) * x ^ s := by
  unfold negBinomPoly
  rw [eval₂_finset_sum_real]
  refine sum_congr rfl fun s _ ↦ ?_
  simp [eval₂_mul, eval₂_pow, eval₂_X]

lemma eval₂_real_negBinomPoly_le (N : ℕ) :
    ∑ s ∈ range (N + 1), (Nat.choose (N + s) s : ℝ) * (1 / 5 : ℝ) ^ s ≤
      (5 / 4 : ℝ) ^ (N + 1) := by
  suffices hind : ∀ K : ℕ,
      (4 / 5 : ℝ) ^ (K + 1) *
        (∑ s ∈ range (N + 1), (Nat.choose (K + s) s : ℝ) * (1 / 5 : ℝ) ^ s) ≤ 1 by
    have hN := hind N
    calc
      ∑ s ∈ range (N + 1), (Nat.choose (N + s) s : ℝ) * (1 / 5 : ℝ) ^ s
        = (5 / 4 : ℝ) ^ (N + 1) *
            ((4 / 5 : ℝ) ^ (N + 1) *
              ∑ s ∈ range (N + 1), (Nat.choose (N + s) s : ℝ) * (1 / 5 : ℝ) ^ s) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ (5 / 4 : ℝ) ^ (N + 1) * 1 :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = (5 / 4 : ℝ) ^ (N + 1) := mul_one _
  intro K
  induction K with
  | zero =>
      have h0 := congr_arg (Polynomial.eval₂ (Int.castRingHom ℝ) (1 / 5 : ℝ))
        (one_sub_X_mul_negBinomPoly_zero N)
      simp only [eval₂_mul, eval₂_sub, eval₂_one, eval₂_X, eval₂_pow, eval₂_negBinomPoly_eq] at h0
      have hsub : (1 - (1 / 5 : ℝ)) = 4 / 5 := by norm_num
      rw [hsub] at h0
      rw [pow_one, h0]
      have : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (N + 1) := by positivity
      linarith
  | succ K ih =>
      have hs := congr_arg (Polynomial.eval₂ (Int.castRingHom ℝ) (1 / 5 : ℝ))
        (one_sub_X_mul_negBinomPoly_succ N K)
      simp only [eval₂_mul, eval₂_sub, eval₂_one, eval₂_X, eval₂_C, eval₂_pow,
        eval₂_negBinomPoly_eq, Int.coe_castRingHom, Int.cast_natCast] at hs
      have hsub : (1 - (1 / 5 : ℝ)) = 4 / 5 := by norm_num
      rw [hsub] at hs
      have hdrop : (0 : ℝ) ≤ (Nat.choose (K + 1 + N) N : ℝ) * (1 / 5 : ℝ) ^ (N + 1) := by
        positivity
      have hstep : (4 / 5 : ℝ) *
          (∑ s ∈ range (N + 1), (Nat.choose (K + 1 + s) s : ℝ) * (1 / 5 : ℝ) ^ s) ≤
          ∑ s ∈ range (N + 1), (Nat.choose (K + s) s : ℝ) * (1 / 5 : ℝ) ^ s := by
        linarith
      calc
        (4 / 5 : ℝ) ^ (K + 1 + 1) *
            (∑ s ∈ range (N + 1), (Nat.choose (K + 1 + s) s : ℝ) * (1 / 5 : ℝ) ^ s)
          = (4 / 5 : ℝ) ^ (K + 1) *
              ((4 / 5 : ℝ) *
                ∑ s ∈ range (N + 1), (Nat.choose (K + 1 + s) s : ℝ) * (1 / 5 : ℝ) ^ s) := by
              rw [pow_succ]; ring
        _ ≤ (4 / 5 : ℝ) ^ (K + 1) *
              ∑ s ∈ range (N + 1), (Nat.choose (K + s) s : ℝ) * (1 / 5 : ℝ) ^ s :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ 1 := ih

lemma padeC_top_abs_le (m : ℕ) :
    |(padeC m (4 * m) : ℝ)| ≤ (5 / 4 : ℝ) * (43659 / 2 : ℝ) ^ (2 * m) := by
  have htop := congr_arg (fun z : ℤ ↦ (z : ℝ)) (padeC_top_eq_sum m)
  push_cast at htop
  rw [htop]
  suffices hscaled :
      |∑ r ∈ range (4 * m + 1),
        ((padeP m).coeff r : ℝ) * (Nat.choose (4 * m + (4 * m - r)) (4 * m - r) : ℝ)| *
          (1 / 5 : ℝ) ^ (4 * m) ≤
        (349272 / 625 : ℝ) ^ (2 * m) * (5 / 4 : ℝ) ^ (4 * m + 1) by
    have hmul := mul_le_mul_of_nonneg_right hscaled (show (0 : ℝ) ≤ (5 : ℝ) ^ (4 * m) by positivity)
    have hcancel : (1 / 5 : ℝ) ^ (4 * m) * (5 : ℝ) ^ (4 * m) = 1 := by
      rw [← mul_pow]; norm_num
    rw [mul_assoc, hcancel, mul_one] at hmul
    refine hmul.trans_eq ?_
    have h4m : 4 * m = 2 * (2 * m) := by omega
    rw [pow_succ (5 / 4 : ℝ) (4 * m), h4m, pow_mul (5 / 4 : ℝ) 2 (2 * m),
      pow_mul (5 : ℝ) 2 (2 * m)]
    have : (349272 / 625 : ℝ) ^ (2 * m) * (((5 / 4 : ℝ) ^ 2) ^ (2 * m) * (5 / 4 : ℝ)) *
        ((5 : ℝ) ^ 2) ^ (2 * m) =
        (5 / 4 : ℝ) * ((349272 / 625 : ℝ) * (5 / 4 : ℝ) ^ 2 * (5 : ℝ) ^ 2) ^ (2 * m) := by
      rw [mul_pow, mul_pow]; ring
    rw [this]
    norm_num
  calc
    |∑ r ∈ range (4 * m + 1),
        ((padeP m).coeff r : ℝ) * (Nat.choose (4 * m + (4 * m - r)) (4 * m - r) : ℝ)| *
          (1 / 5 : ℝ) ^ (4 * m)
      ≤ (∑ r ∈ range (4 * m + 1),
          |((padeP m).coeff r : ℝ) * (Nat.choose (4 * m + (4 * m - r)) (4 * m - r) : ℝ)|) *
          (1 / 5 : ℝ) ^ (4 * m) :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ r ∈ range (4 * m + 1),
          (|((padeP m).coeff r : ℝ)| * (1 / 5 : ℝ) ^ r) *
            ((Nat.choose (4 * m + (4 * m - r)) (4 * m - r) : ℝ) *
              (1 / 5 : ℝ) ^ (4 * m - r)) := by
        rw [sum_mul]
        refine sum_congr rfl fun r hr ↦ ?_
        rw [mem_range] at hr
        have hch_abs :
            |((Nat.choose (4 * m + (4 * m - r)) (4 * m - r) : ℕ) : ℝ)| =
              (Nat.choose (4 * m + (4 * m - r)) (4 * m - r) : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_mul, hch_abs]
        have hp : (1 / 5 : ℝ) ^ (4 * m) = (1 / 5 : ℝ) ^ r * (1 / 5 : ℝ) ^ (4 * m - r) := by
          rw [← pow_add]; congr 1; omega
        rw [hp]; ring
    _ ≤ (∑ r ∈ range (4 * m + 1), |((padeP m).coeff r : ℝ)| * (1 / 5 : ℝ) ^ r) *
          (∑ s ∈ range (4 * m + 1), (Nat.choose (4 * m + s) s : ℝ) * (1 / 5 : ℝ) ^ s) := by
        rw [sum_mul]
        refine sum_le_sum fun r hr ↦ ?_
        rw [mem_range] at hr
        have hmem : 4 * m - r ∈ range (4 * m + 1) := mem_range.mpr (by omega)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact single_le_sum
          (f := fun s : ℕ ↦ (Nat.choose (4 * m + s) s : ℝ) * (1 / 5 : ℝ) ^ s)
          (fun s _ ↦ by positivity) hmem
    _ ≤ (349272 / 625 : ℝ) ^ (2 * m) * (5 / 4 : ℝ) ^ (4 * m + 1) := by
        refine mul_le_mul ?_ (eval₂_real_negBinomPoly_le (4 * m)) (by positivity) (by positivity)
        have hdeg : ∀ r : ℕ, |((padeP m).coeff r : ℝ)| = ((padeHpos ^ (2 * m)).coeff r : ℝ) := by
          intro r
          exact_mod_cast abs_padeP_coeff_eq m r
        simp_rw [hdeg]
        let M := max (4 * m + 1) ((padeHpos ^ (2 * m)).natDegree + 1)
        have hle1 : ∑ r ∈ range (4 * m + 1), ((padeHpos ^ (2 * m)).coeff r : ℝ) * (1 / 5 : ℝ) ^ r ≤
            ∑ r ∈ range M, ((padeHpos ^ (2 * m)).coeff r : ℝ) * (1 / 5 : ℝ) ^ r := by
          refine sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) fun i _ _ ↦ ?_
          have hnn : (0 : ℝ) ≤ ((padeHpos ^ (2 * m)).coeff i : ℝ) :=
            mod_cast nonnegCoeffs_pow nonnegCoeffs_padeHpos (2 * m) i
          positivity
        have heval : Polynomial.eval₂ (Int.castRingHom ℝ) (1 / 5 : ℝ) (padeHpos ^ (2 * m)) =
            ∑ r ∈ range M, ((padeHpos ^ (2 * m)).coeff r : ℝ) * (1 / 5 : ℝ) ^ r := by
          have hlt : (padeHpos ^ (2 * m)).natDegree < M :=
            Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
          conv_lhs => rw [(padeHpos ^ (2 * m)).as_sum_range_C_mul_X_pow' hlt]
          rw [eval₂_finset_sum_real]
          refine sum_congr rfl fun r _ ↦ ?_
          rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Int.coe_castRingHom]
        have hval : Polynomial.eval₂ (Int.castRingHom ℝ) (1 / 5 : ℝ) (padeHpos ^ (2 * m)) =
            (349272 / 625 : ℝ) ^ (2 * m) := by
          rw [eval₂_pow]
          congr 1
          unfold padeHpos
          simp only [eval₂_mul, eval₂_add, eval₂_pow, eval₂_X, eval₂_ofNat]
          norm_num
        linarith

/-!
## 4. Real Padé Integrand, Explicit Antiderivative, FTC, and Integer Linear Forms
-/

def padeIntegrandW (m : ℕ) (w : ℝ) : ℝ :=
  (Polynomial.eval₂ (Int.castRingHom ℝ) w padeHtilde) ^ (2 * m) /
    (w ^ (4 * m + 1) * (1 - w) ^ (4 * m + 1))

def padeRationalAnti (m : ℕ) (w : ℝ) : ℝ :=
  (∑ d ∈ range (4 * m), ((padeQ m).coeff d : ℝ) * (w ^ (d + 1) / (d + 1 : ℝ))) +
    ∑ j ∈ range (4 * m),
      ((padeC m j : ℝ) / ((4 * m - j : ℕ) : ℝ)) *
        (((1 - w) ^ (4 * m - j))⁻¹ - (w ^ (4 * m - j))⁻¹)

def padeAnti (m : ℕ) (w : ℝ) : ℝ :=
  padeRationalAnti m w + (padeC m (4 * m) : ℝ) * (Real.log w - Real.log (1 - w))

lemma padeIntegrandW_eq_partial_fraction (m : ℕ) (hm : 1 ≤ m) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) :
    padeIntegrandW m w =
      (∑ d ∈ range (4 * m), ((padeQ m).coeff d : ℝ) * w ^ d) +
      (padeC m (4 * m) : ℝ) * (w⁻¹ + (1 - w)⁻¹) +
      ∑ j ∈ range (4 * m),
        (padeC m j : ℝ) * ((w ^ (4 * m + 1 - j))⁻¹ + ((1 - w) ^ (4 * m + 1 - j))⁻¹) := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hden : w ^ (4 * m + 1) * (1 - w) ^ (4 * m + 1) ≠ 0 := by positivity
  have hP := congr_arg (Polynomial.eval₂ (Int.castRingHom ℝ) w) (padeP_eq_partial_fraction m)
  unfold padeP at hP
  have hQ : Polynomial.eval₂ (Int.castRingHom ℝ) w (padeQ m) =
      ∑ d ∈ range (4 * m), ((padeQ m).coeff d : ℝ) * w ^ d := by
    have hlt : (padeQ m).natDegree < 4 * m :=
      Nat.lt_of_le_of_lt (padeQ_natDegree_le m hm) (by omega)
    conv_lhs => rw [(padeQ m).as_sum_range_C_mul_X_pow' hlt]
    rw [eval₂_finset_sum_real]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Int.coe_castRingHom]
  simp only [eval₂_pow, eval₂_add, eval₂_mul, eval₂_sub, eval₂_one, eval₂_X,
    eval₂_finset_sum_real, eval₂_C, Int.coe_castRingHom] at hP
  rw [hQ, sum_range_succ] at hP
  unfold padeIntegrandW
  rw [hP, add_div, add_div]
  have hq_div : (∑ d ∈ range (4 * m), ((padeQ m).coeff d : ℝ) * w ^ d) *
      (w ^ (4 * m + 1) * (1 - w) ^ (4 * m + 1)) /
        (w ^ (4 * m + 1) * (1 - w) ^ (4 * m + 1)) =
      ∑ d ∈ range (4 * m), ((padeQ m).coeff d : ℝ) * w ^ d :=
    mul_div_cancel_right₀ _ hden
  have htop_div : (padeC m (4 * m) : ℝ) *
      (w ^ (4 * m) * (1 - w) ^ (4 * m + 1) + (1 - w) ^ (4 * m) * w ^ (4 * m + 1)) /
        (w ^ (4 * m + 1) * (1 - w) ^ (4 * m + 1)) =
      (padeC m (4 * m) : ℝ) * (w⁻¹ + (1 - w)⁻¹) := by
    rw [pow_succ w (4 * m), pow_succ (1 - w) (4 * m)]
    field_simp [hw0.ne', h1w.ne']
  have hlow_div : (∑ x ∈ range (4 * m),
      (padeC m x : ℝ) * (w ^ x * (1 - w) ^ (4 * m + 1) + (1 - w) ^ x * w ^ (4 * m + 1))) /
        (w ^ (4 * m + 1) * (1 - w) ^ (4 * m + 1)) =
      ∑ j ∈ range (4 * m),
        (padeC m j : ℝ) * ((w ^ (4 * m + 1 - j))⁻¹ + ((1 - w) ^ (4 * m + 1 - j))⁻¹) := by
    rw [sum_div]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    have hw_split : w ^ (4 * m + 1) = w ^ j * w ^ (4 * m + 1 - j) := by
      rw [← pow_add]; congr 1; omega
    have h1w_split : (1 - w) ^ (4 * m + 1) = (1 - w) ^ j * (1 - w) ^ (4 * m + 1 - j) := by
      rw [← pow_add]; congr 1; omega
    rw [hw_split, h1w_split]
    field_simp [hw0.ne', h1w.ne']
  rw [hq_div, htop_div, hlow_div]
  ring

lemma hasDerivAt_padeAnti (m : ℕ) (hm : 1 ≤ m) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    HasDerivAt (padeAnti m) (padeIntegrandW m w) w := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  rw [padeIntegrandW_eq_partial_fraction m hm hw0 hw1]
  unfold padeAnti padeRationalAnti
  have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) w := by
    simpa using (hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id' w)
  have hd_poly : HasDerivAt
      (fun x : ℝ ↦ ∑ d ∈ range (4 * m), ((padeQ m).coeff d : ℝ) * (x ^ (d + 1) / (d + 1 : ℝ)))
      (∑ d ∈ range (4 * m), ((padeQ m).coeff d : ℝ) * w ^ d) w := by
    refine HasDerivAt.fun_sum fun d _ ↦ ?_
    have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
    have hpow : HasDerivAt
        (fun x : ℝ ↦ ((padeQ m).coeff d : ℝ) * (x ^ (d + 1) / ((d : ℝ) + 1)))
        (((padeQ m).coeff d : ℝ) * ((((d + 1 : ℕ) : ℝ) * w ^ (d + 1 - 1)) / ((d : ℝ) + 1))) w :=
      ((hasDerivAt_pow (d + 1) w).div_const ((d : ℝ) + 1)).const_mul ((padeQ m).coeff d : ℝ)
    have hderiv_eq :
        ((padeQ m).coeff d : ℝ) * ((((d + 1 : ℕ) : ℝ) * w ^ (d + 1 - 1)) / ((d : ℝ) + 1)) =
          ((padeQ m).coeff d : ℝ) * w ^ d := by
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hd1]
    exact hderiv_eq ▸ hpow
  have hd_poles : HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ range (4 * m),
        ((padeC m j : ℝ) / ((4 * m - j : ℕ) : ℝ)) *
          (((1 - x) ^ (4 * m - j))⁻¹ - (x ^ (4 * m - j))⁻¹))
      (∑ j ∈ range (4 * m),
        (padeC m j : ℝ) * ((w ^ (4 * m + 1 - j))⁻¹ + ((1 - w) ^ (4 * m + 1 - j))⁻¹)) w := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    rw [mem_range] at hj
    set s : ℕ := 4 * m - j with hs_def
    have hs_pos : 1 ≤ s := by omega
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4m1 : 4 * m + 1 - j = s + 1 := by omega
    rw [h4m1]
    have hd_1w_pow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ s)
        ((s : ℝ) * (1 - w) ^ (s - 1) * (-1)) w :=
      (hasDerivAt_pow s (1 - w)).comp w hd_sub
    have hd_1w_inv : HasDerivAt (fun x : ℝ ↦ ((1 - x) ^ s)⁻¹)
        (-((s : ℝ) * (1 - w) ^ (s - 1) * (-1)) / ((1 - w) ^ s) ^ 2) w :=
      hd_1w_pow.fun_inv (pow_ne_zero s h1w.ne')
    have hd_w_inv : HasDerivAt (fun x : ℝ ↦ (x ^ s)⁻¹)
        (-((s : ℝ) * w ^ (s - 1)) / (w ^ s) ^ 2) w :=
      (hasDerivAt_pow s w).fun_inv (pow_ne_zero s hw0.ne')
    have hcomb : HasDerivAt
        (fun x : ℝ ↦ ((padeC m j : ℝ) / (s : ℝ)) * (((1 - x) ^ s)⁻¹ - (x ^ s)⁻¹))
        (((padeC m j : ℝ) / (s : ℝ)) *
          (-((s : ℝ) * (1 - w) ^ (s - 1) * (-1)) / ((1 - w) ^ s) ^ 2 -
            (-((s : ℝ) * w ^ (s - 1)) / (w ^ s) ^ 2))) w :=
      (hd_1w_inv.fun_sub hd_w_inv).const_mul ((padeC m j : ℝ) / (s : ℝ))
    have hderiv_eq :
        ((padeC m j : ℝ) / (s : ℝ)) *
          (-((s : ℝ) * (1 - w) ^ (s - 1) * (-1)) / ((1 - w) ^ s) ^ 2 -
            (-((s : ℝ) * w ^ (s - 1)) / (w ^ s) ^ 2)) =
          (padeC m j : ℝ) * ((w ^ (s + 1))⁻¹ + ((1 - w) ^ (s + 1))⁻¹) := by
      have hw_sq : (w ^ s) ^ 2 = w ^ (s - 1) * w ^ (s + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h1w_sq : ((1 - w) ^ s) ^ 2 = (1 - w) ^ (s - 1) * (1 - w) ^ (s + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hw_sq, h1w_sq]
      field_simp [hs_ne, hw0.ne', h1w.ne']
      ring
    exact hderiv_eq ▸ hcomb
  have hd_log : HasDerivAt
      (fun x : ℝ ↦ (padeC m (4 * m) : ℝ) * (Real.log x - Real.log (1 - x)))
      ((padeC m (4 * m) : ℝ) * (w⁻¹ + (1 - w)⁻¹)) w := by
    have h1 : HasDerivAt Real.log w⁻¹ w := Real.hasDerivAt_log hw0.ne'
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((1 - w)⁻¹ * (-1)) w :=
      (Real.hasDerivAt_log h1w.ne').comp w hd_sub
    have hcomb : HasDerivAt
        (fun x : ℝ ↦ (padeC m (4 * m) : ℝ) * (Real.log x - Real.log (1 - x)))
        ((padeC m (4 * m) : ℝ) * (w⁻¹ - (1 - w)⁻¹ * (-1))) w :=
      (h1.fun_sub h2).const_mul (padeC m (4 * m) : ℝ)
    have hderiv_eq :
        (padeC m (4 * m) : ℝ) * (w⁻¹ - (1 - w)⁻¹ * (-1)) =
          (padeC m (4 * m) : ℝ) * (w⁻¹ + (1 - w)⁻¹) := by ring
    exact hderiv_eq ▸ hcomb
  convert (hd_poly.fun_add hd_poles).fun_add hd_log using 1
  ring

lemma continuousOn_padeIntegrandW (m : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ContinuousOn (padeIntegrandW m) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  unfold padeIntegrandW
  have hnum : Continuous fun w : ℝ ↦
      (Polynomial.eval₂ (Int.castRingHom ℝ) w padeHtilde) ^ (2 * m) := by
    have hbase : Continuous fun w : ℝ ↦ Polynomial.eval₂ (Int.castRingHom ℝ) w padeHtilde := by
      simpa only [eval_map] using (padeHtilde.map (Int.castRingHom ℝ)).continuous
    exact hbase.pow (2 * m)
  have hden : Continuous fun w : ℝ ↦ w ^ (4 * m + 1) * (1 - w) ^ (4 * m + 1) := by
    fun_prop
  refine hnum.continuousOn.div hden.continuousOn fun w hw ↦ ?_
  have hw0 : 0 < w := lt_of_lt_of_le ha hw.1
  have hw1 : 0 < 1 - w := sub_pos.mpr (lt_of_le_of_lt hw.2 hb)
  positivity

lemma dvd_lcmUpto_int {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (k : ℤ) ∣ (Nat.lcmUpto n : ℤ) :=
  Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩))

lemma exists_int_scaled_padeRationalAnti_half (m : ℕ) (hm : 1 ≤ m) :
    ∃ Z : ℤ,
      (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * padeRationalAnti m (1 / 2) = (Z : ℝ) := by
  unfold padeRationalAnti
  have hpole : ∑ j ∈ range (4 * m),
      ((padeC m j : ℝ) / ((4 * m - j : ℕ) : ℝ)) *
        (((1 - (1 / 2 : ℝ)) ^ (4 * m - j))⁻¹ - ((1 / 2 : ℝ) ^ (4 * m - j))⁻¹) = 0 := by
    refine sum_eq_zero fun j _ ↦ ?_
    have : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [this, sub_self, mul_zero]
  rw [hpole, add_zero, mul_sum]
  suffices hterm : ∀ d : ℕ, ∃ z : ℤ, d ∈ range (4 * m) →
      (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
        (((padeQ m).coeff d : ℝ) * ((1 / 2 : ℝ) ^ (d + 1) / (d + 1 : ℝ))) = (z : ℝ) by
    choose z hz using hterm
    refine ⟨∑ d ∈ range (4 * m), z d, ?_⟩
    rw [Int.cast_sum]
    exact sum_congr rfl fun d hd ↦ hz d hd
  intro d
  by_cases hd : d ∈ range (4 * m)
  swap
  · exact ⟨0, fun h ↦ (hd h).elim⟩
  rw [mem_range] at hd
  obtain ⟨u, hu⟩ := dvd_lcmUpto_int (k := d + 1) (n := 4 * m) (by omega) (by omega)
  have h2dvd : (2 : ℤ) ^ (d + 1) ∣ (padeQ m).coeff d := by
    have h2_70 : (2 : ℤ) ^ (d + 1) ∣ (70 : ℤ) ^ (d + 2) :=
      (pow_dvd_pow 2 (show d + 1 ≤ d + 2 by omega)).trans (pow_dvd_pow_of_dvd (by norm_num) _)
    exact h2_70.trans (seventy_pow_dvd_padeQ m hm d)
  obtain ⟨q, hq⟩ := h2dvd
  refine ⟨u * (2 : ℤ) ^ (2 * m) * q, fun _ ↦ ?_⟩
  have huR : (Nat.lcmUpto (4 * m) : ℝ) = ((d + 1 : ℕ) : ℝ) * (u : ℝ) := by
    exact_mod_cast hu
  have hqR : ((padeQ m).coeff d : ℝ) = (2 : ℝ) ^ (d + 1) * (q : ℝ) := by
    exact_mod_cast hq
  rw [huR, hqR]
  have hd1_ne : (d + 1 : ℝ) ≠ 0 := by positivity
  have h2_ne : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
  push_cast
  have hhalf : (1 / 2 : ℝ) ^ (d + 1) = ((2 : ℝ) ^ (d + 1))⁻¹ := by
    rw [one_div, inv_pow]
  rw [hhalf]
  field_simp [hd1_ne, h2_ne]

lemma exists_int_scaled_padeRationalAnti_four_sevenths (m : ℕ) (hm : 1 ≤ m) :
    ∃ Z : ℤ,
      (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * padeRationalAnti m (4 / 7) = (Z : ℝ) := by
  unfold padeRationalAnti
  rw [mul_add, mul_sum, mul_sum]
  have hpoly : ∃ Z₁ : ℤ,
      (∑ d ∈ range (4 * m),
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
          (((padeQ m).coeff d : ℝ) * ((4 / 7 : ℝ) ^ (d + 1) / (d + 1 : ℝ)))) = (Z₁ : ℝ) := by
    suffices hterm : ∀ d : ℕ, ∃ z : ℤ, d ∈ range (4 * m) →
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
          (((padeQ m).coeff d : ℝ) * ((4 / 7 : ℝ) ^ (d + 1) / (d + 1 : ℝ))) = (z : ℝ) by
      choose z hz using hterm
      refine ⟨∑ d ∈ range (4 * m), z d, ?_⟩
      rw [Int.cast_sum]
      exact sum_congr rfl fun d hd ↦ hz d hd
    intro d
    by_cases hd : d ∈ range (4 * m)
    swap
    · exact ⟨0, fun h ↦ (hd h).elim⟩
    rw [mem_range] at hd
    obtain ⟨u, hu⟩ := dvd_lcmUpto_int (k := d + 1) (n := 4 * m) (by omega) (by omega)
    have h7dvd : (7 : ℤ) ^ (d + 1) ∣ (padeQ m).coeff d := by
      have h7_70 : (7 : ℤ) ^ (d + 1) ∣ (70 : ℤ) ^ (d + 2) :=
        (pow_dvd_pow 7 (show d + 1 ≤ d + 2 by omega)).trans (pow_dvd_pow_of_dvd (by norm_num) _)
      exact h7_70.trans (seventy_pow_dvd_padeQ m hm d)
    obtain ⟨q, hq⟩ := h7dvd
    refine ⟨u * (2 : ℤ) ^ (2 * m) * q * (4 : ℤ) ^ (d + 1), fun _ ↦ ?_⟩
    have huR : (Nat.lcmUpto (4 * m) : ℝ) = ((d + 1 : ℕ) : ℝ) * (u : ℝ) := by exact_mod_cast hu
    have hqR : ((padeQ m).coeff d : ℝ) = (7 : ℝ) ^ (d + 1) * (q : ℝ) := by exact_mod_cast hq
    rw [huR, hqR, div_pow]
    have hd1_ne : (d + 1 : ℝ) ≠ 0 := by positivity
    have h7_ne : (7 : ℝ) ^ (d + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hd1_ne, h7_ne]
  have hpole : ∃ Z₂ : ℤ,
      (∑ j ∈ range (4 * m),
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
          (((padeC m j : ℝ) / ((4 * m - j : ℕ) : ℝ)) *
            (((1 - (4 / 7 : ℝ)) ^ (4 * m - j))⁻¹ - ((4 / 7 : ℝ) ^ (4 * m - j))⁻¹))) = (Z₂ : ℝ) := by
    suffices hterm : ∀ j : ℕ, ∃ z : ℤ, j ∈ range (4 * m) →
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
          (((padeC m j : ℝ) / ((4 * m - j : ℕ) : ℝ)) *
            (((1 - (4 / 7 : ℝ)) ^ (4 * m - j))⁻¹ - ((4 / 7 : ℝ) ^ (4 * m - j))⁻¹)) = (z : ℝ) by
      choose z hz using hterm
      refine ⟨∑ j ∈ range (4 * m), z j, ?_⟩
      rw [Int.cast_sum]
      exact sum_congr rfl fun j hj ↦ hz j hj
    intro j
    by_cases hj : j ∈ range (4 * m)
    swap
    · exact ⟨0, fun h ↦ (hj h).elim⟩
    rw [mem_range] at hj
    set s : ℕ := 4 * m - j
    obtain ⟨u, hu⟩ := dvd_lcmUpto_int (k := s) (n := 4 * m) (by omega) (by omega)
    obtain ⟨q₃, hq₃⟩ := three_pow_dvd_padeC m j (by omega)
    have h4dvd : (4 : ℤ) ^ s ∣ (2 : ℤ) ^ (2 * m) * padeC m j := by
      have h4eq : (4 : ℤ) ^ s = (2 : ℤ) ^ (2 * s) := by
        have : (4 : ℤ) = 2 ^ 2 := by norm_num
        rw [this, ← pow_mul]
      rw [h4eq]
      by_cases hjm : j ≤ 3 * m
      · obtain ⟨q₂, hq₂⟩ := two_pow_double_dvd_padeC m j hjm
        refine ⟨q₂, ?_⟩
        rw [hq₂, ← mul_assoc, ← pow_add]
        congr 2; omega
      · have h2s : 2 * s ≤ 2 * m := by omega
        exact (pow_dvd_pow 2 h2s).mul_right _
    obtain ⟨q₄, hq₄⟩ := h4dvd
    refine ⟨u * (7 : ℤ) ^ s * ((2 : ℤ) ^ (2 * m) * q₃ - q₄), fun _ ↦ ?_⟩
    have huR : (Nat.lcmUpto (4 * m) : ℝ) = (s : ℝ) * (u : ℝ) := by exact_mod_cast hu
    have hq₃R : (padeC m j : ℝ) = (3 : ℝ) ^ s * (q₃ : ℝ) := by exact_mod_cast hq₃
    have hq₄R : (2 : ℝ) ^ (2 * m) * (padeC m j : ℝ) = (4 : ℝ) ^ s * (q₄ : ℝ) := by
      exact_mod_cast hq₄
    have hsub : (1 - (4 / 7 : ℝ)) = 3 / 7 := by norm_num
    rw [hsub, div_pow, div_pow, inv_div, inv_div]
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h3_ne : (3 : ℝ) ^ s ≠ 0 := by positivity
    have h4_ne : (4 : ℝ) ^ s ≠ 0 := by positivity
    rw [huR]
    push_cast
    calc
      (s : ℝ) * (u : ℝ) * (2 : ℝ) ^ (2 * m) *
          ((padeC m j : ℝ) / (s : ℝ) * ((7 : ℝ) ^ s / (3 : ℝ) ^ s - (7 : ℝ) ^ s / (4 : ℝ) ^ s))
        = (u : ℝ) * (7 : ℝ) ^ s *
            ((2 : ℝ) ^ (2 * m) * ((padeC m j : ℝ) / (3 : ℝ) ^ s) -
              ((2 : ℝ) ^ (2 * m) * (padeC m j : ℝ)) / (4 : ℝ) ^ s) := by
          field_simp [hs_ne, h3_ne, h4_ne]
      _ = (u : ℝ) * (7 : ℝ) ^ s * ((2 : ℝ) ^ (2 * m) * (q₃ : ℝ) - (q₄ : ℝ)) := by
          rw [hq₄R, mul_div_cancel_left₀ _ h4_ne, hq₃R, mul_div_cancel_left₀ _ h3_ne]
  obtain ⟨Z₁, hZ₁⟩ := hpoly
  obtain ⟨Z₂, hZ₂⟩ := hpole
  exact ⟨Z₁ + Z₂, by rw [hZ₁, hZ₂, Int.cast_add]⟩

lemma exists_int_scaled_padeRationalAnti_three_fifths (m : ℕ) (hm : 1 ≤ m) :
    ∃ Z : ℤ,
      (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * padeRationalAnti m (3 / 5) = (Z : ℝ) := by
  unfold padeRationalAnti
  rw [mul_add, mul_sum, mul_sum]
  have hpoly : ∃ Z₁ : ℤ,
      (∑ d ∈ range (4 * m),
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
          (((padeQ m).coeff d : ℝ) * ((3 / 5 : ℝ) ^ (d + 1) / (d + 1 : ℝ)))) = (Z₁ : ℝ) := by
    suffices hterm : ∀ d : ℕ, ∃ z : ℤ, d ∈ range (4 * m) →
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
          (((padeQ m).coeff d : ℝ) * ((3 / 5 : ℝ) ^ (d + 1) / (d + 1 : ℝ))) = (z : ℝ) by
      choose z hz using hterm
      refine ⟨∑ d ∈ range (4 * m), z d, ?_⟩
      rw [Int.cast_sum]
      exact sum_congr rfl fun d hd ↦ hz d hd
    intro d
    by_cases hd : d ∈ range (4 * m)
    swap
    · exact ⟨0, fun h ↦ (hd h).elim⟩
    rw [mem_range] at hd
    obtain ⟨u, hu⟩ := dvd_lcmUpto_int (k := d + 1) (n := 4 * m) (by omega) (by omega)
    have h5dvd : (5 : ℤ) ^ (d + 1) ∣ (padeQ m).coeff d := by
      have h5_70 : (5 : ℤ) ^ (d + 1) ∣ (70 : ℤ) ^ (d + 2) :=
        (pow_dvd_pow 5 (show d + 1 ≤ d + 2 by omega)).trans (pow_dvd_pow_of_dvd (by norm_num) _)
      exact h5_70.trans (seventy_pow_dvd_padeQ m hm d)
    obtain ⟨q, hq⟩ := h5dvd
    refine ⟨u * (2 : ℤ) ^ (2 * m) * q * (3 : ℤ) ^ (d + 1), fun _ ↦ ?_⟩
    have huR : (Nat.lcmUpto (4 * m) : ℝ) = ((d + 1 : ℕ) : ℝ) * (u : ℝ) := by exact_mod_cast hu
    have hqR : ((padeQ m).coeff d : ℝ) = (5 : ℝ) ^ (d + 1) * (q : ℝ) := by exact_mod_cast hq
    rw [huR, hqR, div_pow]
    have hd1_ne : (d + 1 : ℝ) ≠ 0 := by positivity
    have h5_ne : (5 : ℝ) ^ (d + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hd1_ne, h5_ne]
  have hpole : ∃ Z₂ : ℤ,
      (∑ j ∈ range (4 * m),
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
          (((padeC m j : ℝ) / ((4 * m - j : ℕ) : ℝ)) *
            (((1 - (3 / 5 : ℝ)) ^ (4 * m - j))⁻¹ - ((3 / 5 : ℝ) ^ (4 * m - j))⁻¹))) = (Z₂ : ℝ) := by
    suffices hterm : ∀ j : ℕ, ∃ z : ℤ, j ∈ range (4 * m) →
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
          (((padeC m j : ℝ) / ((4 * m - j : ℕ) : ℝ)) *
            (((1 - (3 / 5 : ℝ)) ^ (4 * m - j))⁻¹ - ((3 / 5 : ℝ) ^ (4 * m - j))⁻¹)) = (z : ℝ) by
      choose z hz using hterm
      refine ⟨∑ j ∈ range (4 * m), z j, ?_⟩
      rw [Int.cast_sum]
      exact sum_congr rfl fun j hj ↦ hz j hj
    intro j
    by_cases hj : j ∈ range (4 * m)
    swap
    · exact ⟨0, fun h ↦ (hj h).elim⟩
    rw [mem_range] at hj
    set s : ℕ := 4 * m - j
    obtain ⟨u, hu⟩ := dvd_lcmUpto_int (k := s) (n := 4 * m) (by omega) (by omega)
    obtain ⟨q₂, hq₂⟩ := two_pow_dvd_padeC m j (by omega)
    obtain ⟨q₃, hq₃⟩ := three_pow_dvd_padeC m j (by omega)
    refine ⟨u * (2 : ℤ) ^ (2 * m) * (5 : ℤ) ^ s * (q₂ - q₃), fun _ ↦ ?_⟩
    have huR : (Nat.lcmUpto (4 * m) : ℝ) = (s : ℝ) * (u : ℝ) := by exact_mod_cast hu
    have hq₂R : (padeC m j : ℝ) = (2 : ℝ) ^ s * (q₂ : ℝ) := by exact_mod_cast hq₂
    have hq₃R : (padeC m j : ℝ) = (3 : ℝ) ^ s * (q₃ : ℝ) := by exact_mod_cast hq₃
    have hsub : (1 - (3 / 5 : ℝ)) = 2 / 5 := by norm_num
    rw [hsub, div_pow, div_pow, inv_div, inv_div]
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2_ne : (2 : ℝ) ^ s ≠ 0 := by positivity
    have h3_ne : (3 : ℝ) ^ s ≠ 0 := by positivity
    rw [huR]
    push_cast
    calc
      (s : ℝ) * (u : ℝ) * (2 : ℝ) ^ (2 * m) *
          ((padeC m j : ℝ) / (s : ℝ) * ((5 : ℝ) ^ s / (2 : ℝ) ^ s - (5 : ℝ) ^ s / (3 : ℝ) ^ s))
        = (u : ℝ) * (2 : ℝ) ^ (2 * m) * (5 : ℝ) ^ s *
            ((padeC m j : ℝ) / (2 : ℝ) ^ s - (padeC m j : ℝ) / (3 : ℝ) ^ s) := by
          field_simp [hs_ne, h2_ne, h3_ne]
      _ = (u : ℝ) * (2 : ℝ) ^ (2 * m) * (5 : ℝ) ^ s * ((q₂ : ℝ) - (q₃ : ℝ)) := by
          rw [hq₂R, mul_div_cancel_left₀ _ h2_ne, ← hq₂R, hq₃R, mul_div_cancel_left₀ _ h3_ne]
  obtain ⟨Z₁, hZ₁⟩ := hpoly
  obtain ⟨Z₂, hZ₂⟩ := hpole
  exact ⟨Z₁ + Z₂, by rw [hZ₁, hZ₂, Int.cast_add]⟩

def padeScale (m : ℕ) : ℝ := (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m)

def padeI1 (m : ℕ) : ℝ := padeScale m * ∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW m w

def padeI2 (m : ℕ) : ℝ := padeScale m * ∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW m w

lemma pade_linear_forms (m : ℕ) (hm : 1 ≤ m) :
    ∃ (r P₁ P₂ : ℤ),
      padeI1 m = (r : ℝ) * Real.log (4 / 3) - (P₁ : ℝ) ∧
      padeI2 m = (r : ℝ) * Real.log (9 / 8) - (P₂ : ℝ) ∧
      |(r : ℝ)| ≤ (5 / 4 : ℝ) * (Nat.lcmUpto (4 * m) : ℝ) * (43659 : ℝ) ^ (2 * m) := by
  obtain ⟨Z₀, hZ₀⟩ := exists_int_scaled_padeRationalAnti_half m hm
  obtain ⟨Z₁, hZ₁⟩ := exists_int_scaled_padeRationalAnti_four_sevenths m hm
  obtain ⟨Z₂, hZ₂⟩ := exists_int_scaled_padeRationalAnti_three_fifths m hm
  let r : ℤ := (Nat.lcmUpto (4 * m) : ℤ) * (2 : ℤ) ^ (2 * m) * padeC m (4 * m)
  refine ⟨r, Z₀ - Z₁, Z₁ - Z₂, ?_, ?_, ?_⟩
  · have hftc : ∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW m w =
        padeAnti m (4 / 7) - padeAnti m (1 / 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro w hw
        rw [Set.uIcc_of_le (by norm_num)] at hw
        exact hasDerivAt_padeAnti m hm (by linarith [hw.1]) (by linarith [hw.2])
      · exact (continuousOn_padeIntegrandW m (by norm_num) (by norm_num) (by norm_num)).intervalIntegrable
    unfold padeI1 padeScale
    rw [hftc]
    unfold padeAnti
    have hlog1 : (Real.log (4 / 7 : ℝ) - Real.log (1 - 4 / 7)) -
        (Real.log (1 / 2 : ℝ) - Real.log (1 - 1 / 2)) = Real.log (4 / 3) := by
      have s1 : (1 - (4 / 7 : ℝ)) = 3 / 7 := by norm_num
      have s2 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [s1, s2, sub_self, sub_zero, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hr : (r : ℝ) =
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * (padeC m (4 * m) : ℝ) := by
      dsimp [r]; push_cast; rfl
    have hlin : (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
        ((padeRationalAnti m (4 / 7) +
            (padeC m (4 * m) : ℝ) * (Real.log (4 / 7) - Real.log (1 - 4 / 7))) -
          (padeRationalAnti m (1 / 2) +
            (padeC m (4 * m) : ℝ) * (Real.log (1 / 2) - Real.log (1 - 1 / 2)))) =
        ((Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * (padeC m (4 * m) : ℝ)) *
          ((Real.log (4 / 7) - Real.log (1 - 4 / 7)) -
            (Real.log (1 / 2) - Real.log (1 - 1 / 2))) +
          ((Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * padeRationalAnti m (4 / 7)) -
          ((Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * padeRationalAnti m (1 / 2)) := by
      ring
    rw [hlin, hlog1, ← hr, hZ₁, hZ₀]
    push_cast; ring
  · have hftc : ∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW m w =
        padeAnti m (3 / 5) - padeAnti m (4 / 7) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro w hw
        rw [Set.uIcc_of_le (by norm_num)] at hw
        exact hasDerivAt_padeAnti m hm (by linarith [hw.1]) (by linarith [hw.2])
      · exact (continuousOn_padeIntegrandW m (by norm_num) (by norm_num) (by norm_num)).intervalIntegrable
    unfold padeI2 padeScale
    rw [hftc]
    unfold padeAnti
    have hlog2 : (Real.log (3 / 5 : ℝ) - Real.log (1 - 3 / 5)) -
        (Real.log (4 / 7 : ℝ) - Real.log (1 - 4 / 7)) = Real.log (9 / 8) := by
      have s1 : (1 - (3 / 5 : ℝ)) = 2 / 5 := by norm_num
      have s2 : (1 - (4 / 7 : ℝ)) = 3 / 7 := by norm_num
      rw [s1, s2, ← Real.log_div (by norm_num) (by norm_num),
        ← Real.log_div (by norm_num) (by norm_num),
        ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hr : (r : ℝ) =
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * (padeC m (4 * m) : ℝ) := by
      dsimp [r]; push_cast; rfl
    have hlin : (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
        ((padeRationalAnti m (3 / 5) +
            (padeC m (4 * m) : ℝ) * (Real.log (3 / 5) - Real.log (1 - 3 / 5))) -
          (padeRationalAnti m (4 / 7) +
            (padeC m (4 * m) : ℝ) * (Real.log (4 / 7) - Real.log (1 - 4 / 7)))) =
        ((Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * (padeC m (4 * m) : ℝ)) *
          ((Real.log (3 / 5) - Real.log (1 - 3 / 5)) -
            (Real.log (4 / 7) - Real.log (1 - 4 / 7))) +
          ((Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * padeRationalAnti m (3 / 5)) -
          ((Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * padeRationalAnti m (4 / 7)) := by
      ring
    rw [hlin, hlog2, ← hr, hZ₂, hZ₁]
    push_cast; ring
  · have hr : (r : ℝ) =
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * (padeC m (4 * m) : ℝ) := by
      dsimp [r]; push_cast; rfl
    rw [hr, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m))]
    calc
      (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) * |(padeC m (4 * m) : ℝ)|
        ≤ (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
            ((5 / 4 : ℝ) * (43659 / 2 : ℝ) ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left (padeC_top_abs_le m) (by positivity)
      _ = (5 / 4 : ℝ) * (Nat.lcmUpto (4 * m) : ℝ) *
            ((2 : ℝ) * (43659 / 2 : ℝ)) ^ (2 * m) := by
          rw [mul_pow]; ring
      _ = (5 / 4 : ℝ) * (Nat.lcmUpto (4 * m) : ℝ) * (43659 : ℝ) ^ (2 * m) := by norm_num

/-!
## 5. Rational Cubic Kernel Brackets & Two-Sided Integral Estimates
-/

def padeG (y : ℝ) : ℝ := y * (y - 25) * (y - 49) / (1225 - y) ^ 2

lemma padeIntegrandW_eq_kernel (m : ℕ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    padeIntegrandW m w = (padeG ((70 * w - 35) ^ 2)) ^ (2 * m) / (w * (1 - w)) := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hden1 : w * (1 - w) ≠ 0 := by positivity
  have h1225 : 1225 - (70 * w - 35) ^ 2 = 4900 * (w * (1 - w)) := by ring
  have hden2 : 1225 - (70 * w - 35) ^ 2 ≠ 0 := by rw [h1225]; positivity
  have hH : Polynomial.eval₂ (Int.castRingHom ℝ) w padeHtilde =
      (5 * w - 2) * (7 * w - 3) * (2 * w - 1) ^ 2 * (7 * w - 4) * (5 * w - 3) := by
    unfold padeHtilde
    simp only [eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_ofNat, eval₂_one]
  have hG : padeG ((70 * w - 35) ^ 2) =
      ((5 * w - 2) * (7 * w - 3) * (2 * w - 1) ^ 2 * (7 * w - 4) * (5 * w - 3)) /
        (w * (1 - w)) ^ 2 := by
    unfold padeG
    rw [h1225]
    field_simp [hden1]
    ring
  unfold padeIntegrandW
  rw [hH, hG, div_pow, ← pow_mul]
  have hpow : w ^ (4 * m + 1) * (1 - w) ^ (4 * m + 1) =
      (w * (1 - w)) ^ (2 * (2 * m)) * (w * (1 - w)) := by
    rw [← mul_pow, show 4 * m + 1 = 2 * (2 * m) + 1 by omega, pow_succ]
  rw [hpow, div_div]

lemma padeG_abs_le_I1 {y : ℝ} (hy0 : 0 ≤ y) (hy25 : y ≤ 25) :
    |padeG y| ≤ 3975 / 1000000 := by
  unfold padeG
  have hden : 0 < (1225 - y) ^ 2 := by nlinarith
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by norm_num)]
  have hnum_nonneg : 0 ≤ y * (25 - y) * (49 - y) :=
    mul_nonneg (mul_nonneg hy0 (by linarith)) (by linarith)
  have habs : |y * (y - 25) * (y - 49)| = y * (25 - y) * (49 - y) := by
    have : y * (y - 25) * (y - 49) = y * (25 - y) * (49 - y) := by ring
    rw [this, abs_of_nonneg hnum_nonneg]
  rw [habs]
  have hsos : 3975 * (1225 - y) ^ 2 - 1000000 * (y * (25 - y) * (49 - y)) =
      (52734375 - 1000000 * y) * (y - 26587 / 2500) ^ 2 + (12493185 / 16 - 35823 * y / 50) := by
    ring
  nlinarith [sq_nonneg (y - 26587 / 2500)]

lemma padeG_abs_ge_I1 {y : ℝ} (hy1 : 21 / 2 ≤ y) (hy2 : y ≤ 43 / 4) :
    3973 / 1000000 ≤ |padeG y| := by
  unfold padeG
  have hden : 0 < (1225 - y) ^ 2 := by nlinarith
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ (by norm_num) hden]
  have hnum_nonneg : 0 ≤ y * (25 - y) * (49 - y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have habs : |y * (y - 25) * (y - 49)| = y * (25 - y) * (49 - y) := by
    have : y * (y - 25) * (y - 49) = y * (25 - y) * (49 - y) := by ring
    rw [this, abs_of_nonneg hnum_nonneg]
  rw [habs]
  set t : ℝ := y - 21 / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 / 4 := by dsimp [t]; linarith
  have hy_eq : y = 21 / 2 + t := by dsimp [t]; ring
  rw [hy_eq]
  have hpoly : (21 / 2 + t) * (25 - (21 / 2 + t)) * (49 - (21 / 2 + t)) * 1000000 -
      3973 * (1225 - (21 / 2 + t)) ^ 2 =
      1000000 * t ^ 3 + t * (11400417 - 42503973 * t) + 5637107 / 4 := by
    ring
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  nlinarith

lemma padeG_abs_le_I2 {y : ℝ} (hy25 : 25 ≤ y) (hy49 : y ≤ 49) :
    |padeG y| ≤ 3882 / 1000000 := by
  unfold padeG
  have hden : 0 < (1225 - y) ^ 2 := by nlinarith
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by norm_num)]
  have hnum_nonneg : 0 ≤ y * (y - 25) * (49 - y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have habs : |y * (y - 25) * (y - 49)| = y * (y - 25) * (49 - y) := by
    have : y * (y - 25) * (y - 49) = -(y * (y - 25) * (49 - y)) := by ring
    rw [this, abs_neg, abs_of_nonneg hnum_nonneg]
  rw [habs]
  have hsos : 3882 * (1225 - y) ^ 2 - 1000000 * (y * (y - 25) * (49 - y)) =
      (1000000 * y + 3845482) * (y - 48651 / 1250) ^ 2 +
        (140512717959 / 781250 - 688118 * y / 625) := by
    ring
  nlinarith [sq_nonneg (y - 48651 / 1250)]

lemma padeG_abs_ge_I2 {y : ℝ} (hy1 : 155 / 4 ≤ y) (hy2 : y ≤ 39) :
    3880 / 1000000 ≤ |padeG y| := by
  unfold padeG
  have hden : 0 < (1225 - y) ^ 2 := by nlinarith
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ (by norm_num) hden]
  have hnum_nonneg : 0 ≤ y * (y - 25) * (49 - y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have habs : |y * (y - 25) * (y - 49)| = y * (y - 25) * (49 - y) := by
    have : y * (y - 25) * (y - 49) = -(y * (y - 25) * (49 - y)) := by ring
    rw [this, abs_neg, abs_of_nonneg hnum_nonneg]
  rw [habs]
  set t : ℝ := y - 155 / 4
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 / 4 := by dsimp [t]; linarith
  have hy_eq : y = 155 / 4 + t := by dsimp [t]; ring
  rw [hy_eq]
  have hpoly : (155 / 4 + t) * (155 / 4 + t - 25) * (49 - (155 / 4 + t)) * 1000000 -
      3880 * (1225 - (155 / 4 + t)) ^ 2 =
      t * (14517800 - 42253880 * t - 1000000 * t ^ 2) + 2869125 / 2 := by
    ring
  nlinarith [sq_nonneg t]

lemma pow_two_mul_eq_abs_pow (x : ℝ) (m : ℕ) : x ^ (2 * m) = |x| ^ (2 * m) := by
  rw [pow_mul, pow_mul, sq_abs]

lemma padeIntegrandW_nonneg (m : ℕ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    0 ≤ padeIntegrandW m w := by
  rw [padeIntegrandW_eq_kernel m hw0 hw1, pow_two_mul_eq_abs_pow]
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  positivity

lemma integral_I1_bounds (m : ℕ) :
    (1 / 700 : ℝ) * (3973 / 1000000 : ℝ) ^ (2 * m) ≤
      ∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW m w ∧
    ∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW m w ≤
      (7 / 24 : ℝ) * (3975 / 1000000 : ℝ) ^ (2 * m) := by
  have hint_all : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 4 / 7 →
      IntervalIntegrable (padeIntegrandW m) MeasureTheory.volume a b := fun a b ha hab hb ↦
    (continuousOn_padeIntegrandW m (by linarith) hab (by linarith)).intervalIntegrable
  constructor
  · -- Split `[1/2, 4/7]` at `153/280` and `1531/2800`
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (1 / 2) (153 / 280) (by norm_num) (by norm_num) (by norm_num))
      (hint_all (153 / 280) (4 / 7) (by norm_num) (by norm_num) (by norm_num))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (153 / 280) (1531 / 2800) (by norm_num) (by norm_num) (by norm_num))
      (hint_all (1531 / 2800) (4 / 7) (by norm_num) (by norm_num) (by norm_num))
    rw [← hsplit1, ← hsplit2]
    have hnn1 : 0 ≤ ∫ w in (1 / 2 : ℝ)..(153 / 280), padeIntegrandW m w :=
      intervalIntegral.integral_nonneg (by norm_num) fun w hw ↦
        padeIntegrandW_nonneg m (by linarith [hw.1]) (by linarith [hw.2])
    have hnn3 : 0 ≤ ∫ w in (1531 / 2800 : ℝ)..(4 / 7), padeIntegrandW m w :=
      intervalIntegral.integral_nonneg (by norm_num) fun w hw ↦
        padeIntegrandW_nonneg m (by linarith [hw.1]) (by linarith [hw.2])
    have hmid : (1 / 700 : ℝ) * (3973 / 1000000 : ℝ) ^ (2 * m) ≤
        ∫ w in (153 / 280 : ℝ)..(1531 / 2800), padeIntegrandW m w := by
      have hconst : ∫ _w in (153 / 280 : ℝ)..(1531 / 2800),
          (4 : ℝ) * (3973 / 1000000 : ℝ) ^ (2 * m) =
          (1 / 700 : ℝ) * (3973 / 1000000 : ℝ) ^ (2 * m) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const
        (hint_all (153 / 280) (1531 / 2800) (by norm_num) (by norm_num) (by norm_num))
        fun w hw ↦ ?_
      rw [padeIntegrandW_eq_kernel m (by linarith [hw.1]) (by linarith [hw.2]),
        pow_two_mul_eq_abs_pow (padeG ((70 * w - 35) ^ 2))]
      have hy1 : 21 / 2 ≤ (70 * w - 35) ^ 2 := by nlinarith [hw.1]
      have hy2 : (70 * w - 35) ^ 2 ≤ 43 / 4 := by nlinarith [hw.1, hw.2]
      have hg := pow_le_pow_left₀ (by norm_num) (padeG_abs_ge_I1 hy1 hy2) (2 * m)
      have hw_prod : w * (1 - w) ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
      have hw_pos : 0 < w * (1 - w) := mul_pos (by linarith [hw.1]) (by linarith [hw.2])
      rw [le_div_iff₀ hw_pos]
      calc
        4 * (3973 / 1000000 : ℝ) ^ (2 * m) * (w * (1 - w))
          ≤ 4 * (3973 / 1000000 : ℝ) ^ (2 * m) * (1 / 4) :=
            mul_le_mul_of_nonneg_left hw_prod (by positivity)
        _ = (3973 / 1000000 : ℝ) ^ (2 * m) := by ring
        _ ≤ |padeG ((70 * w - 35) ^ 2)| ^ (2 * m) := hg
    linarith
  · have hconst : ∫ _w in (1 / 2 : ℝ)..(4 / 7),
        (49 / 12 : ℝ) * (3975 / 1000000 : ℝ) ^ (2 * m) =
        (7 / 24 : ℝ) * (3975 / 1000000 : ℝ) ^ (2 * m) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hint_all (1 / 2) (4 / 7) (by norm_num) (by norm_num) (by norm_num))
      intervalIntegrable_const fun w hw ↦ ?_
    rw [padeIntegrandW_eq_kernel m (by linarith [hw.1]) (by linarith [hw.2]),
      pow_two_mul_eq_abs_pow (padeG ((70 * w - 35) ^ 2))]
    have hy0 : 0 ≤ (70 * w - 35) ^ 2 := sq_nonneg _
    have hy25 : (70 * w - 35) ^ 2 ≤ 25 := by nlinarith [hw.1, hw.2]
    have hg := pow_le_pow_left₀ (abs_nonneg _) (padeG_abs_le_I1 hy0 hy25) (2 * m)
    have hw_prod : 12 / 49 ≤ w * (1 - w) := by nlinarith [hw.1, hw.2]
    have hw_pos : 0 < w * (1 - w) := by linarith
    rw [div_le_iff₀ hw_pos]
    calc
      |padeG ((70 * w - 35) ^ 2)| ^ (2 * m)
        ≤ (3975 / 1000000 : ℝ) ^ (2 * m) := hg
      _ = (49 / 12 : ℝ) * (3975 / 1000000 : ℝ) ^ (2 * m) * (12 / 49) := by ring
      _ ≤ (49 / 12 : ℝ) * (3975 / 1000000 : ℝ) ^ (2 * m) * (w * (1 - w)) :=
          mul_le_mul_of_nonneg_left hw_prod (by positivity)

lemma integral_I2_bounds (m : ℕ) :
    (1 / 1750 : ℝ) * (3880 / 1000000 : ℝ) ^ (2 * m) ≤
      ∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW m w ∧
    ∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW m w ≤
      (5 / 42 : ℝ) * (3882 / 1000000 : ℝ) ^ (2 * m) := by
  have hint_all : ∀ a b : ℝ, 4 / 7 ≤ a → a ≤ b → b ≤ 3 / 5 →
      IntervalIntegrable (padeIntegrandW m) MeasureTheory.volume a b := fun a b ha hab hb ↦
    (continuousOn_padeIntegrandW m (by linarith) hab (by linarith)).intervalIntegrable
  constructor
  · have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (4 / 7) (4123 / 7000) (by norm_num) (by norm_num) (by norm_num))
      (hint_all (4123 / 7000) (3 / 5) (by norm_num) (by norm_num) (by norm_num))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (4123 / 7000) (4124 / 7000) (by norm_num) (by norm_num) (by norm_num))
      (hint_all (4124 / 7000) (3 / 5) (by norm_num) (by norm_num) (by norm_num))
    rw [← hsplit1, ← hsplit2]
    have hnn1 : 0 ≤ ∫ w in (4 / 7 : ℝ)..(4123 / 7000), padeIntegrandW m w :=
      intervalIntegral.integral_nonneg (by norm_num) fun w hw ↦
        padeIntegrandW_nonneg m (by linarith [hw.1]) (by linarith [hw.2])
    have hnn3 : 0 ≤ ∫ w in (4124 / 7000 : ℝ)..(3 / 5), padeIntegrandW m w :=
      intervalIntegral.integral_nonneg (by norm_num) fun w hw ↦
        padeIntegrandW_nonneg m (by linarith [hw.1]) (by linarith [hw.2])
    have hmid : (1 / 1750 : ℝ) * (3880 / 1000000 : ℝ) ^ (2 * m) ≤
        ∫ w in (4123 / 7000 : ℝ)..(4124 / 7000), padeIntegrandW m w := by
      have hconst : ∫ _w in (4123 / 7000 : ℝ)..(4124 / 7000),
          (4 : ℝ) * (3880 / 1000000 : ℝ) ^ (2 * m) =
          (1 / 1750 : ℝ) * (3880 / 1000000 : ℝ) ^ (2 * m) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const
        (hint_all (4123 / 7000) (4124 / 7000) (by norm_num) (by norm_num) (by norm_num))
        fun w hw ↦ ?_
      rw [padeIntegrandW_eq_kernel m (by linarith [hw.1]) (by linarith [hw.2]),
        pow_two_mul_eq_abs_pow (padeG ((70 * w - 35) ^ 2))]
      have hy1 : 155 / 4 ≤ (70 * w - 35) ^ 2 := by nlinarith [hw.1]
      have hy2 : (70 * w - 35) ^ 2 ≤ 39 := by nlinarith [hw.1, hw.2]
      have hg := pow_le_pow_left₀ (by norm_num) (padeG_abs_ge_I2 hy1 hy2) (2 * m)
      have hw_prod : w * (1 - w) ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
      have hw_pos : 0 < w * (1 - w) := mul_pos (by linarith [hw.1]) (by linarith [hw.2])
      rw [le_div_iff₀ hw_pos]
      calc
        4 * (3880 / 1000000 : ℝ) ^ (2 * m) * (w * (1 - w))
          ≤ 4 * (3880 / 1000000 : ℝ) ^ (2 * m) * (1 / 4) :=
            mul_le_mul_of_nonneg_left hw_prod (by positivity)
        _ = (3880 / 1000000 : ℝ) ^ (2 * m) := by ring
        _ ≤ |padeG ((70 * w - 35) ^ 2)| ^ (2 * m) := hg
    linarith
  · have hconst : ∫ _w in (4 / 7 : ℝ)..(3 / 5),
        (25 / 6 : ℝ) * (3882 / 1000000 : ℝ) ^ (2 * m) =
        (5 / 42 : ℝ) * (3882 / 1000000 : ℝ) ^ (2 * m) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hint_all (4 / 7) (3 / 5) (by norm_num) (by norm_num) (by norm_num))
      intervalIntegrable_const fun w hw ↦ ?_
    rw [padeIntegrandW_eq_kernel m (by linarith [hw.1]) (by linarith [hw.2]),
      pow_two_mul_eq_abs_pow (padeG ((70 * w - 35) ^ 2))]
    have hy25 : 25 ≤ (70 * w - 35) ^ 2 := by nlinarith [hw.1]
    have hy49 : (70 * w - 35) ^ 2 ≤ 49 := by nlinarith [hw.1, hw.2]
    have hg := pow_le_pow_left₀ (abs_nonneg _) (padeG_abs_le_I2 hy25 hy49) (2 * m)
    have hw_prod : 6 / 25 ≤ w * (1 - w) := by nlinarith [hw.1, hw.2]
    have hw_pos : 0 < w * (1 - w) := by linarith
    rw [div_le_iff₀ hw_pos]
    calc
      |padeG ((70 * w - 35) ^ 2)| ^ (2 * m)
        ≤ (3882 / 1000000 : ℝ) ^ (2 * m) := hg
      _ = (25 / 6 : ℝ) * (3882 / 1000000 : ℝ) ^ (2 * m) * (6 / 25) := by ring
      _ ≤ (25 / 6 : ℝ) * (3882 / 1000000 : ℝ) ^ (2 * m) * (w * (1 - w)) :=
          mul_le_mul_of_nonneg_left hw_prod (by positivity)

/-!
## 6. Asymptotic `lcmUpto` Bounds & Large-Denominator Elimination (`κ = 6`)
-/

lemma eventually_lcmUpto_geometric_bounds :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (271 / 100 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ) ∧
        (Nat.lcmUpto n : ℝ) ≤ (68 / 25 : ℝ) ^ n := by
  have hlow_log : Real.log (271 / 100) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have hhigh_log : 1 < Real.log (68 / 25) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have htend := Nat.tendsto_log_lcmUpto_div_atTop
  have hev1 : ∀ᶠ n : ℕ in atTop, Real.log (271 / 100) < Real.log (Nat.lcmUpto n) / (n : ℝ) :=
    (tendsto_order.mp htend).1 _ hlow_log
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.log (Nat.lcmUpto n) / (n : ℝ) < Real.log (68 / 25) :=
    (tendsto_order.mp htend).2 _ hhigh_log
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      Real.log (271 / 100) < Real.log (Nat.lcmUpto n) / (n : ℝ) ∧
      Real.log (Nat.lcmUpto n) / (n : ℝ) < Real.log (68 / 25) :=
    (eventually_ge_atTop 1).and (hev1.and hev2)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn1, h1, h2⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_lcm_pos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos n)
  rw [lt_div_iff₀ hn_pos] at h1
  rw [div_lt_iff₀ hn_pos] at h2
  constructor
  · rw [← Real.log_le_log_iff (by positivity) h_lcm_pos, Real.log_pow]
    linarith
  · rw [← Real.log_le_log_iff h_lcm_pos (by positivity), Real.log_pow]
    linarith

lemma two_index_ratio_noncancellation {z r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (_hr₂ : 0 < r₂) (hratio : r₂ < (1 / 3 : ℝ) * r₁) :
    1 / 2 ≤ |1 + z * r₁| ∨ 1 / 2 ≤ |1 + z * r₂| := by
  by_contra hneg
  push Not at hneg
  rcases hneg with ⟨h1, h2⟩
  rw [abs_lt] at h1 h2
  have hz_neg : z < 0 := by
    by_contra hznn
    push Not at hznn
    have : 0 ≤ z * r₁ := mul_nonneg hznn hr₁.le
    linarith [h1.2]
  have hzr1 : (-z) * r₁ < 3 / 2 := by linarith [h1.1]
  have hzr2 : (-z) * r₂ < 1 / 2 := by
    calc
      (-z) * r₂ < (-z) * ((1 / 3 : ℝ) * r₁) :=
        mul_lt_mul_of_pos_left hratio (neg_pos.mpr hz_neg)
      _ = (1 / 3 : ℝ) * ((-z) * r₁) := by ring
      _ < (1 / 3 : ℝ) * (3 / 2) := by linarith
      _ = 1 / 2 := by norm_num
  linarith [h2.1]

lemma eventually_ratio_shift_lt_third :
    ∃ K₁ : ℕ, 1 ≤ K₁ ∧ ∀ k ≥ K₁,
      padeI2 (21 * k) / padeI1 (21 * k) <
        (1 / 3 : ℝ) * (padeI2 (20 * k) / padeI1 (20 * k)) := by
  have hrho : (3882 / 3973 : ℝ) ^ 42 * (3975 / 3880 : ℝ) ^ 40 ≤ 199 / 200 := by
    norm_num
  have htend : Tendsto (fun k : ℕ ↦ (42535 : ℝ) * (199 / 200 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (42535 : ℝ)
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ (42535 : ℝ) * (199 / 200 : ℝ) ^ k < 1 / 3 :=
    (eventually_ge_atTop 1).and ((tendsto_order.mp htend).2 (1 / 3) (by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K₁, hK₁⟩ := hev
  refine ⟨max 1 K₁, le_max_left _ _, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hpow_lt⟩ := hK₁ k ((le_max_right 1 K₁).trans hk)
  have hscale_pos : ∀ m : ℕ, 0 < padeScale m := fun m ↦ by
    unfold padeScale
    exact mul_pos (Nat.cast_pos.mpr (Nat.lcmUpto_pos _)) (by positivity)
  have hquot : ∀ m : ℕ, padeI2 m / padeI1 m =
      (∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW m w) /
        (∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW m w) := fun m ↦ by
    unfold padeI1 padeI2
    exact mul_div_mul_left _ _ (hscale_pos m).ne'
  rw [hquot (21 * k), hquot (20 * k)]
  have hb1_21 := integral_I1_bounds (21 * k)
  have hb2_21 := integral_I2_bounds (21 * k)
  have hb1_20 := integral_I1_bounds (20 * k)
  have hb2_20 := integral_I2_bounds (20 * k)
  have hint1_21_pos : 0 < ∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW (21 * k) w :=
    lt_of_lt_of_le (by positivity) hb1_21.1
  have hint1_20_pos : 0 < ∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW (20 * k) w :=
    lt_of_lt_of_le (by positivity) hb1_20.1
  have hup21 : (∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW (21 * k) w) /
      (∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW (21 * k) w) ≤
      (250 / 3 : ℝ) * ((3882 / 3973 : ℝ) ^ 42) ^ k := by
    rw [div_le_iff₀ hint1_21_pos]
    calc
      ∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW (21 * k) w
        ≤ (5 / 42 : ℝ) * (3882 / 1000000 : ℝ) ^ (2 * (21 * k)) := hb2_21.2
      _ = (250 / 3 : ℝ) * ((3882 / 3973 : ℝ) ^ 42) ^ k *
            ((1 / 700 : ℝ) * (3973 / 1000000 : ℝ) ^ (2 * (21 * k))) := by
          rw [show 2 * (21 * k) = 42 * k by omega, pow_mul, pow_mul]
          have : ((3882 / 3973 : ℝ) ^ 42) ^ k * ((3973 / 1000000 : ℝ) ^ 42) ^ k =
              (((3882 / 3973 : ℝ) * (3973 / 1000000 : ℝ)) ^ 42) ^ k := by
            rw [← mul_pow, ← mul_pow]
          have hnum : (3882 / 3973 : ℝ) * (3973 / 1000000 : ℝ) = 3882 / 1000000 := by norm_num
          calc
            (5 / 42 : ℝ) * ((3882 / 1000000 : ℝ) ^ 42) ^ k
              = ((250 / 3 : ℝ) * (1 / 700 : ℝ)) *
                  ((((3882 / 3973 : ℝ) * (3973 / 1000000 : ℝ)) ^ 42) ^ k) := by
                rw [hnum]; norm_num
            _ = ((250 / 3 : ℝ) * (1 / 700 : ℝ)) *
                  (((3882 / 3973 : ℝ) ^ 42) ^ k * ((3973 / 1000000 : ℝ) ^ 42) ^ k) := by
                rw [this]
            _ = (250 / 3 : ℝ) * ((3882 / 3973 : ℝ) ^ 42) ^ k *
                  ((1 / 700 : ℝ) * ((3973 / 1000000 : ℝ) ^ 42) ^ k) := by ring
      _ ≤ (250 / 3 : ℝ) * ((3882 / 3973 : ℝ) ^ 42) ^ k *
            ∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW (21 * k) w :=
          mul_le_mul_of_nonneg_left hb1_21.1 (by positivity)
  have hlo20 : (12 / 6125 : ℝ) * ((3880 / 3975 : ℝ) ^ 40) ^ k ≤
      (∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW (20 * k) w) /
        (∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW (20 * k) w) := by
    rw [le_div_iff₀ hint1_20_pos]
    calc
      (12 / 6125 : ℝ) * ((3880 / 3975 : ℝ) ^ 40) ^ k *
          ∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW (20 * k) w
        ≤ (12 / 6125 : ℝ) * ((3880 / 3975 : ℝ) ^ 40) ^ k *
            ((7 / 24 : ℝ) * (3975 / 1000000 : ℝ) ^ (2 * (20 * k))) :=
          mul_le_mul_of_nonneg_left hb1_20.2 (by positivity)
      _ = (1 / 1750 : ℝ) * (3880 / 1000000 : ℝ) ^ (2 * (20 * k)) := by
          rw [show 2 * (20 * k) = 40 * k by omega, pow_mul, pow_mul]
          have : ((3880 / 3975 : ℝ) ^ 40) ^ k * ((3975 / 1000000 : ℝ) ^ 40) ^ k =
              (((3880 / 3975 : ℝ) * (3975 / 1000000 : ℝ)) ^ 40) ^ k := by
            rw [← mul_pow, ← mul_pow]
          have hnum : (3880 / 3975 : ℝ) * (3975 / 1000000 : ℝ) = 3880 / 1000000 := by norm_num
          calc
            (12 / 6125 : ℝ) * ((3880 / 3975 : ℝ) ^ 40) ^ k *
                ((7 / 24 : ℝ) * ((3975 / 1000000 : ℝ) ^ 40) ^ k)
              = (12 / 6125 * (7 / 24) : ℝ) *
                  (((3880 / 3975 : ℝ) ^ 40) ^ k * ((3975 / 1000000 : ℝ) ^ 40) ^ k) := by ring
            _ = (1 / 1750 : ℝ) * ((3880 / 1000000 : ℝ) ^ 40) ^ k := by
                rw [this, hnum]; norm_num
      _ ≤ ∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW (20 * k) w := hb2_20.1
  have hpos20 : (0 : ℝ) < ((3880 / 3975 : ℝ) ^ 40) ^ k := by positivity
  calc
    (∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW (21 * k) w) /
        (∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW (21 * k) w)
      ≤ (250 / 3 : ℝ) * ((3882 / 3973 : ℝ) ^ 42) ^ k := hup21
    _ = ((250 / 3) / (12 / 6125) : ℝ) *
          (((3882 / 3973 : ℝ) ^ 42 * (3975 / 3880 : ℝ) ^ 40) ^ k) *
          ((12 / 6125 : ℝ) * ((3880 / 3975 : ℝ) ^ 40) ^ k) := by
        rw [mul_pow]
        have hcancel : ((3975 / 3880 : ℝ) ^ 40) ^ k * ((3880 / 3975 : ℝ) ^ 40) ^ k = 1 := by
          rw [← mul_pow, ← mul_pow]; norm_num
        calc
          (250 / 3 : ℝ) * ((3882 / 3973 : ℝ) ^ 42) ^ k
            = (250 / 3 : ℝ) * ((3882 / 3973 : ℝ) ^ 42) ^ k * 1 := (mul_one _).symm
          _ = (250 / 3 : ℝ) * ((3882 / 3973 : ℝ) ^ 42) ^ k *
                (((3975 / 3880 : ℝ) ^ 40) ^ k * ((3880 / 3975 : ℝ) ^ 40) ^ k) := by rw [hcancel]
          _ = ((250 / 3) / (12 / 6125) : ℝ) *
                (((3882 / 3973 : ℝ) ^ 42) ^ k * ((3975 / 3880 : ℝ) ^ 40) ^ k) *
                ((12 / 6125 : ℝ) * ((3880 / 3975 : ℝ) ^ 40) ^ k) := by ring
    _ ≤ (42535 : ℝ) * (199 / 200 : ℝ) ^ k *
          ((12 / 6125 : ℝ) * ((3880 / 3975 : ℝ) ^ 40) ^ k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : ((250 / 3) / (12 / 6125) : ℝ) ≤ 42535 := by norm_num
        have h2 : ((3882 / 3973 : ℝ) ^ 42 * (3975 / 3880 : ℝ) ^ 40) ^ k ≤
            (199 / 200 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hrho k
        exact mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ < (1 / 3 : ℝ) * ((12 / 6125 : ℝ) * ((3880 / 3975 : ℝ) ^ 40) ^ k) :=
        mul_lt_mul_of_pos_right hpow_lt (by positivity)
    _ ≤ (1 / 3 : ℝ) *
          ((∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW (20 * k) w) /
            (∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW (20 * k) w)) :=
        mul_le_mul_of_nonneg_left hlo20 (by norm_num)

lemma large_v_irrationality_measure :
    ∃ (V₀ : ℕ) (c₀ : ℝ), 1 ≤ V₀ ∧ 0 < c₀ ∧
      ∀ (v : ℕ) (u : ℤ), V₀ ≤ v →
        c₀ / ((v : ℝ) ^ 6) ≤ |(v : ℝ) * (Real.log (3 / 2) / Real.log 2) - (u : ℝ)| := by
  obtain ⟨N₀, hN₀⟩ := eventually_lcmUpto_geometric_bounds
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := eventually_ratio_shift_lt_third
  let K₀ : ℕ := max K₁ (N₀ + 1)
  have hK₀_pos : 1 ≤ K₀ := le_trans hK₁_pos (le_max_left _ _)
  let V₀ : ℕ := ⌈(289 : ℝ) ^ (20 * K₀)⌉₊ + 1
  have hV₀_pos : 1 ≤ V₀ := by dsimp [V₀]; omega
  -- Per-`m` geometric bounds for any `m ≥ 20 * K₀` (so `4 * m ≥ N₀` and `1 ≤ m`)
  have hm_bounds : ∀ m : ℕ, 20 * K₀ ≤ m →
      padeI1 m ≤ (1 / 289 : ℝ) ^ m ∧
      padeI2 m ≤ (1 / 289 : ℝ) ^ m ∧
      (1 / 1750 : ℝ) * (1 / 308 : ℝ) ^ m ≤ padeI1 m ∧
      (1 / 1750 : ℝ) * (1 / 308 : ℝ) ^ m ≤ padeI2 m ∧
      (Nat.lcmUpto (4 * m) : ℝ) ≤ (68 / 25 : ℝ) ^ (4 * m) := by
    intro m hm
    have h4m : N₀ ≤ 4 * m := by
      have : N₀ + 1 ≤ K₀ := le_max_right _ _
      omega
    obtain ⟨hlcm_lo, hlcm_hi⟩ := hN₀ (4 * m) h4m
    have hb1 := integral_I1_bounds m
    have hb2 := integral_I2_bounds m
    have hbase_up1 : (68 / 25 : ℝ) ^ 4 * 2 ^ 2 * (3975 / 1000000 : ℝ) ^ 2 ≤ 1 / 289 := by
      norm_num
    have hbase_up2 : (68 / 25 : ℝ) ^ 4 * 2 ^ 2 * (3882 / 1000000 : ℝ) ^ 2 ≤ 1 / 289 := by
      norm_num
    have hbase_lo1 : (1 / 308 : ℝ) ≤ (271 / 100 : ℝ) ^ 4 * 2 ^ 2 * (3973 / 1000000 : ℝ) ^ 2 := by
      norm_num
    have hbase_lo2 : (1 / 308 : ℝ) ≤ (271 / 100 : ℝ) ^ 4 * 2 ^ 2 * (3880 / 1000000 : ℝ) ^ 2 := by
      norm_num
    refine ⟨?_, ?_, ?_, ?_, hlcm_hi⟩
    · unfold padeI1 padeScale
      calc
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
            ∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW m w
          ≤ (68 / 25 : ℝ) ^ (4 * m) * (2 : ℝ) ^ (2 * m) *
              ((7 / 24 : ℝ) * (3975 / 1000000 : ℝ) ^ (2 * m)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hlcm_hi (by positivity)) hb1.2
              (lt_of_lt_of_le (by positivity) hb1.1).le (by positivity)
        _ ≤ (1 : ℝ) * ((68 / 25 : ℝ) ^ 4 * 2 ^ 2 * (3975 / 1000000 : ℝ) ^ 2) ^ m := by
            rw [pow_mul (68 / 25 : ℝ) 4 m, pow_mul (2 : ℝ) 2 m,
              pow_mul (3975 / 1000000 : ℝ) 2 m, mul_pow, mul_pow]
            have h724 : (7 / 24 : ℝ) ≤ 1 := by norm_num
            have hprod_nn : (0 : ℝ) ≤
                ((68 / 25 : ℝ) ^ 4) ^ m * ((2 : ℝ) ^ 2) ^ m *
                  ((3975 / 1000000 : ℝ) ^ 2) ^ m := by positivity
            linarith [mul_le_mul_of_nonneg_right h724 hprod_nn]
        _ ≤ (1 / 289 : ℝ) ^ m := by
            rw [one_mul]
            exact pow_le_pow_left₀ (by positivity) hbase_up1 m
    · unfold padeI2 padeScale
      calc
        (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
            ∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW m w
          ≤ (68 / 25 : ℝ) ^ (4 * m) * (2 : ℝ) ^ (2 * m) *
              ((5 / 42 : ℝ) * (3882 / 1000000 : ℝ) ^ (2 * m)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hlcm_hi (by positivity)) hb2.2
              (lt_of_lt_of_le (by positivity) hb2.1).le (by positivity)
        _ ≤ (1 : ℝ) * ((68 / 25 : ℝ) ^ 4 * 2 ^ 2 * (3882 / 1000000 : ℝ) ^ 2) ^ m := by
            rw [pow_mul (68 / 25 : ℝ) 4 m, pow_mul (2 : ℝ) 2 m,
              pow_mul (3882 / 1000000 : ℝ) 2 m, mul_pow, mul_pow]
            have h542 : (5 / 42 : ℝ) ≤ 1 := by norm_num
            have hprod_nn : (0 : ℝ) ≤
                ((68 / 25 : ℝ) ^ 4) ^ m * ((2 : ℝ) ^ 2) ^ m *
                  ((3882 / 1000000 : ℝ) ^ 2) ^ m := by positivity
            linarith [mul_le_mul_of_nonneg_right h542 hprod_nn]
        _ ≤ (1 / 289 : ℝ) ^ m := by
            rw [one_mul]
            exact pow_le_pow_left₀ (by positivity) hbase_up2 m
    · unfold padeI1 padeScale
      calc
        (1 / 1750 : ℝ) * (1 / 308 : ℝ) ^ m
          ≤ (1 / 700 : ℝ) * ((271 / 100 : ℝ) ^ 4 * 2 ^ 2 * (3973 / 1000000 : ℝ) ^ 2) ^ m := by
            refine mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) hbase_lo1 m)
              (by positivity) (by norm_num)
        _ = (271 / 100 : ℝ) ^ (4 * m) * (2 : ℝ) ^ (2 * m) *
              ((1 / 700 : ℝ) * (3973 / 1000000 : ℝ) ^ (2 * m)) := by
            rw [pow_mul (271 / 100 : ℝ) 4 m, pow_mul (2 : ℝ) 2 m,
              pow_mul (3973 / 1000000 : ℝ) 2 m, mul_pow, mul_pow]
            ring
        _ ≤ (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
              ∫ w in (1 / 2 : ℝ)..(4 / 7), padeIntegrandW m w :=
            mul_le_mul (mul_le_mul_of_nonneg_right hlcm_lo (by positivity)) hb1.1
              (by positivity) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    · unfold padeI2 padeScale
      calc
        (1 / 1750 : ℝ) * (1 / 308 : ℝ) ^ m
          ≤ (1 / 1750 : ℝ) * ((271 / 100 : ℝ) ^ 4 * 2 ^ 2 * (3880 / 1000000 : ℝ) ^ 2) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase_lo2 m) (by norm_num)
        _ = (271 / 100 : ℝ) ^ (4 * m) * (2 : ℝ) ^ (2 * m) *
              ((1 / 1750 : ℝ) * (3880 / 1000000 : ℝ) ^ (2 * m)) := by
            rw [pow_mul (271 / 100 : ℝ) 4 m, pow_mul (2 : ℝ) 2 m,
              pow_mul (3880 / 1000000 : ℝ) 2 m, mul_pow, mul_pow]
            ring
        _ ≤ (Nat.lcmUpto (4 * m) : ℝ) * (2 : ℝ) ^ (2 * m) *
              ∫ w in (4 / 7 : ℝ)..(3 / 5), padeIntegrandW m w :=
            mul_le_mul (mul_le_mul_of_nonneg_right hlcm_lo (by positivity)) hb2.1
              (by positivity) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  -- Define concrete constant `c₀`
  let c₀ : ℝ := min (1 / 2)
    ((1 / (4375 * Real.log 2)) / (((289 : ℝ) ^ 20 * 10) ^ 6))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    exact lt_min (by norm_num) (by positivity)
  refine ⟨V₀, c₀, hV₀_pos, hc₀_pos, fun v u hv ↦ ?_⟩
  set θ : ℝ := Real.log (3 / 2) / Real.log 2
  have hv1 : (1 : ℝ) ≤ (v : ℝ) := mod_cast (le_trans hV₀_pos hv)
  by_cases hhalf : (1 / 2 : ℝ) ≤ |(v : ℝ) * θ - (u : ℝ)|
  · calc
      c₀ / (v : ℝ) ^ 6 ≤ (1 / 2 : ℝ) / 1 :=
        div_le_div₀ (by norm_num) (min_le_left _ _) zero_lt_one (one_le_pow₀ hv1)
      _ = 1 / 2 := div_one _
      _ ≤ |(v : ℝ) * θ - (u : ℝ)| := hhalf
  · push Not at hhalf
    have hθ_pos : 0 < θ := div_pos (Real.log_pos (by norm_num)) hlog2_pos
    have hθ_lt1 : θ < 1 := (div_lt_one hlog2_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num))
    have hu_abs : |(u : ℝ)| ≤ (v : ℝ) := by
      have habs := abs_lt.mp hhalf
      have h1 : -(v : ℤ) - 1 < u := by
        by_contra hle; push Not at hle
        have : (u : ℝ) ≤ -(v : ℝ) - 1 := by exact_mod_cast hle
        nlinarith
      have h2 : u < (v : ℤ) + 1 := by
        by_contra hge; push Not at hge
        have : (v : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast hge
        nlinarith
      have hu_int : -(v : ℤ) ≤ u ∧ u ≤ (v : ℤ) := ⟨by omega, by omega⟩
      rw [abs_le]
      exact ⟨by exact_mod_cast hu_int.1, by exact_mod_cast hu_int.2⟩
    let q₁ : ℤ := (v : ℤ) - 2 * u
    let q₂ : ℤ := (v : ℤ) - u
    have hq₁_abs : |(q₁ : ℝ)| ≤ 3 * (v : ℝ) := by
      have : (q₁ : ℝ) = (v : ℝ) - 2 * (u : ℝ) := by dsimp [q₁]; push_cast; rfl
      rw [this]
      linarith [abs_sub (v : ℝ) (2 * (u : ℝ)), abs_of_pos (lt_of_lt_of_le zero_lt_one hv1),
        show |2 * (u : ℝ)| = 2 * |(u : ℝ)| by rw [abs_mul]; norm_num]
    have hq₂_abs : |(q₂ : ℝ)| ≤ 2 * (v : ℝ) := by
      have : (q₂ : ℝ) = (v : ℝ) - (u : ℝ) := by dsimp [q₂]; push_cast; rfl
      rw [this]
      linarith [abs_sub (v : ℝ) (u : ℝ), abs_of_pos (lt_of_lt_of_le zero_lt_one hv1)]
    let Λ : ℝ := (q₁ : ℝ) * Real.log (4 / 3) + (q₂ : ℝ) * Real.log (9 / 8)
    have hΛ_eq : ((v : ℝ) * θ - (u : ℝ)) * Real.log 2 = Λ := by
      dsimp [θ, Λ, q₁, q₂]
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hlog2_pos.ne']
      have hl32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num)]
      have hl43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hl98 : Real.log (9 / 8 : ℝ) = 2 * Real.log 3 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
          Real.log_pow, Real.log_pow]; ring
      rw [hl32, hl43, hl98]
      push_cast; ring
    -- Choose `k ≥ K₀` with `(289)^(20*(k-1)) < 10*v ≤ (289)^(20*k)`
    have hex_k : ∃ k : ℕ, 10 * (v : ℝ) ≤ (289 : ℝ) ^ (20 * k) := by
      obtain ⟨M, hM⟩ := exists_nat_gt (10 * (v : ℝ))
      refine ⟨M + 1, le_trans hM.le ?_⟩
      have h1 : M ≤ (289 : ℝ) ^ (20 * (M + 1)) := by
        have hnat : M ≤ 289 ^ (20 * (M + 1)) :=
          le_trans (Nat.le_succ M)
            (le_trans (Nat.le_mul_of_pos_left _ (show 0 < 20 by norm_num))
              (Nat.le_of_lt (Nat.lt_pow_self (by norm_num))))
        exact_mod_cast hnat
      exact h1
    classical
    let k : ℕ := Nat.find hex_k
    have hk_spec : 10 * (v : ℝ) ≤ (289 : ℝ) ^ (20 * k) := Nat.find_spec hex_k
    have hk_ge_K0 : K₀ ≤ k := by
      by_contra hlt
      push Not at hlt
      have hv_ge : (289 : ℝ) ^ (20 * K₀) < (v : ℝ) := by
        have : ⌈(289 : ℝ) ^ (20 * K₀)⌉₊ < v := by dsimp [V₀] at hv; omega
        exact lt_of_le_of_lt (Nat.le_ceil _) (mod_cast this)
      have hpow_le : (289 : ℝ) ^ (20 * k) ≤ (289 : ℝ) ^ (20 * K₀) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hk_pos : 1 ≤ k := le_trans hK₀_pos hk_ge_K0
    have hk_prev : (289 : ℝ) ^ (20 * (k - 1)) < 10 * (v : ℝ) := by
      have hmin := Nat.find_min hex_k (show k - 1 < k by omega)
      exact not_le.mp hmin
    have hk_pow_upper : (289 : ℝ) ^ (20 * k) ≤ ((289 : ℝ) ^ 20 * 10) * (v : ℝ) := by
      have hsplit : 20 * k = 20 + 20 * (k - 1) := by omega
      rw [hsplit, pow_add]
      nlinarith [show (0 : ℝ) < (289 : ℝ) ^ 20 by positivity]
    -- Evaluate simultaneous linear forms at `m = 20 * k` and `m' = 21 * k`
    have h_small_err : ∀ m : ℕ, 20 * k ≤ m →
        |(q₁ : ℝ) * padeI1 m + (q₂ : ℝ) * padeI2 m| ≤ 1 / 2 := by
      intro m hm
      obtain ⟨hi1_up, hi2_up, _, _, _⟩ := hm_bounds m (le_trans (Nat.mul_le_mul_left 20 hk_ge_K0) hm)
      have hm_decay : (1 / 289 : ℝ) ^ m ≤ (1 / 289 : ℝ) ^ (20 * k) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      have hinv : (1 / 289 : ℝ) ^ (20 * k) ≤ 1 / (10 * (v : ℝ)) := by
        rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
        exact hk_spec
      have hi1_v : padeI1 m ≤ 1 / (10 * (v : ℝ)) := hi1_up.trans (hm_decay.trans hinv)
      have hi2_v : padeI2 m ≤ 1 / (10 * (v : ℝ)) := hi2_up.trans (hm_decay.trans hinv)
      have hi1_nn : 0 ≤ padeI1 m := by
        unfold padeI1 padeScale
        exact mul_nonneg (by positivity) (lt_of_lt_of_le (by positivity) (integral_I1_bounds m).1).le
      have hi2_nn : 0 ≤ padeI2 m := by
        unfold padeI2 padeScale
        exact mul_nonneg (by positivity) (lt_of_lt_of_le (by positivity) (integral_I2_bounds m).1).le
      calc
        |(q₁ : ℝ) * padeI1 m + (q₂ : ℝ) * padeI2 m|
          ≤ |(q₁ : ℝ) * padeI1 m| + |(q₂ : ℝ) * padeI2 m| := abs_add_le _ _
        _ = |(q₁ : ℝ)| * padeI1 m + |(q₂ : ℝ)| * padeI2 m := by
            rw [abs_mul, abs_mul, abs_of_nonneg hi1_nn, abs_of_nonneg hi2_nn]
        _ ≤ (3 * (v : ℝ)) * (1 / (10 * (v : ℝ))) + (2 * (v : ℝ)) * (1 / (10 * (v : ℝ))) :=
            add_le_add (mul_le_mul hq₁_abs hi1_v hi1_nn (by positivity))
              (mul_le_mul hq₂_abs hi2_v hi2_nn (by positivity))
        _ = 1 / 2 := by
            have hv_ne : (v : ℝ) ≠ 0 := by positivity
            field_simp [hv_ne]; norm_num
    have hex_good : ∃ m_tilde : ℕ, 20 * k ≤ m_tilde ∧ m_tilde ≤ 21 * k ∧
        ∃ r : ℤ,
          |(r : ℝ)| ≤ (5 / 4 : ℝ) * (105000000000 : ℝ) ^ (21 * k) ∧
          (1 / 3500 : ℝ) * (1 / 308 : ℝ) ^ (21 * k) ≤ |(r : ℝ)| * |Λ| := by
      have hm1_pos : 1 ≤ 20 * k := by omega
      have hm2_pos : 1 ≤ 21 * k := by omega
      obtain ⟨r₁, P₁₁, P₁₂, h1_I1, h1_I2, hr₁_up⟩ := pade_linear_forms (20 * k) hm1_pos
      obtain ⟨r₂, P₂₁, P₂₂, h2_I1, h2_I2, hr₂_up⟩ := pade_linear_forms (21 * k) hm2_pos
      have hr_bound_of : ∀ (m : ℕ) (r : ℤ), 20 * k ≤ m → m ≤ 21 * k →
          |(r : ℝ)| ≤ (5 / 4 : ℝ) * (Nat.lcmUpto (4 * m) : ℝ) * (43659 : ℝ) ^ (2 * m) →
          |(r : ℝ)| ≤ (5 / 4 : ℝ) * (105000000000 : ℝ) ^ (21 * k) := by
        intro m r hm_lo hm_hi hr_le
        obtain ⟨_, _, _, _, hlcm⟩ := hm_bounds m (le_trans (Nat.mul_le_mul_left 20 hk_ge_K0) hm_lo)
        have hbase_r : (68 / 25 : ℝ) ^ 4 * (43659 : ℝ) ^ 2 ≤ 105000000000 := by norm_num
        calc
          |(r : ℝ)| ≤ (5 / 4 : ℝ) * (68 / 25 : ℝ) ^ (4 * m) * (43659 : ℝ) ^ (2 * m) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlcm (by norm_num)) (by positivity)
              |> le_trans hr_le
          _ = (5 / 4 : ℝ) * ((68 / 25 : ℝ) ^ 4 * (43659 : ℝ) ^ 2) ^ m := by
              rw [pow_mul (68 / 25 : ℝ) 4 m, pow_mul (43659 : ℝ) 2 m, mul_pow]; ring
          _ ≤ (5 / 4 : ℝ) * (105000000000 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_r m) (by norm_num)
          _ ≤ (5 / 4 : ℝ) * (105000000000 : ℝ) ^ (21 * k) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm_hi) (by norm_num)
      have h_id1 : (r₁ : ℝ) * Λ =
          ((q₁ : ℝ) * padeI1 (20 * k) + (q₂ : ℝ) * padeI2 (20 * k)) +
            ((q₁ * P₁₁ + q₂ * P₁₂ : ℤ) : ℝ) := by
        dsimp [Λ]; rw [h1_I1, h1_I2]; push_cast; ring
      have h_id2 : (r₂ : ℝ) * Λ =
          ((q₁ : ℝ) * padeI1 (21 * k) + (q₂ : ℝ) * padeI2 (21 * k)) +
            ((q₁ * P₂₁ + q₂ * P₂₂ : ℤ) : ℝ) := by
        dsimp [Λ]; rw [h2_I1, h2_I2]; push_cast; ring
      have hsmall_low : (1 / 3500 : ℝ) * (1 / 308 : ℝ) ^ (21 * k) ≤ 1 / 2 := by
        calc
          (1 / 3500 : ℝ) * (1 / 308 : ℝ) ^ (21 * k)
            ≤ (1 / 3500 : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by norm_num
      by_cases hN1 : q₁ * P₁₁ + q₂ * P₁₂ ≠ 0
      · refine ⟨20 * k, le_rfl, by omega, r₁, hr_bound_of (20 * k) r₁ le_rfl (by omega) hr₁_up, ?_⟩
        set E₁ : ℝ := (q₁ : ℝ) * padeI1 (20 * k) + (q₂ : ℝ) * padeI2 (20 * k)
        set M₁ : ℝ := ((q₁ * P₁₁ + q₂ * P₁₂ : ℤ) : ℝ)
        have hint1 : (1 : ℝ) ≤ |M₁| := by
          dsimp only [M₁]
          exact_mod_cast Int.one_le_abs hN1
        have herr1 : |E₁| ≤ 1 / 2 := h_small_err (20 * k) le_rfl
        rw [← abs_mul, h_id1]
        have htri : |M₁| ≤ |E₁ + M₁| + |E₁| := by
          have h := abs_add_le (E₁ + M₁) (-E₁)
          have hcancel : (E₁ + M₁) + (-E₁) = M₁ := by ring
          rw [hcancel, abs_neg] at h
          exact h
        linarith
      · push Not at hN1
        by_cases hN2 : q₁ * P₂₁ + q₂ * P₂₂ ≠ 0
        · refine ⟨21 * k, by omega, le_rfl, r₂, hr_bound_of (21 * k) r₂ (by omega) le_rfl hr₂_up, ?_⟩
          set E₂ : ℝ := (q₁ : ℝ) * padeI1 (21 * k) + (q₂ : ℝ) * padeI2 (21 * k)
          set M₂ : ℝ := ((q₁ * P₂₁ + q₂ * P₂₂ : ℤ) : ℝ)
          have hint2 : (1 : ℝ) ≤ |M₂| := by
            dsimp only [M₂]
            exact_mod_cast Int.one_le_abs hN2
          have herr2 : |E₂| ≤ 1 / 2 := h_small_err (21 * k) (by omega)
          rw [← abs_mul, h_id2]
          have htri : |M₂| ≤ |E₂ + M₂| + |E₂| := by
            have h := abs_add_le (E₂ + M₂) (-E₂)
            have hcancel : (E₂ + M₂) + (-E₂) = M₂ := by ring
            rw [hcancel, abs_neg] at h
            exact h
          linarith
        · push Not at hN2
          rw [hN1, Int.cast_zero, add_zero] at h_id1
          rw [hN2, Int.cast_zero, add_zero] at h_id2
          by_cases hq1_zero : q₁ = 0
          · have hq2_ne : q₂ ≠ 0 := by
              intro hq20
              have : 2 * q₂ - q₁ = (v : ℤ) := by dsimp [q₁, q₂]; ring
              rw [hq1_zero, hq20] at this
              omega
            have hq2_one : (1 : ℝ) ≤ |(q₂ : ℝ)| := by
              have : (1 : ℤ) ≤ |q₂| := Int.one_le_abs hq2_ne
              exact_mod_cast this
            refine ⟨21 * k, by omega, le_rfl, r₂, hr_bound_of (21 * k) r₂ (by omega) le_rfl hr₂_up, ?_⟩
            obtain ⟨_, _, _, hi2_lo, _⟩ := hm_bounds (21 * k) (by
              have := Nat.mul_le_mul_left 20 hk_ge_K0; omega)
            rw [← abs_mul, h_id2, hq1_zero, Int.cast_zero, zero_mul, zero_add, abs_mul,
              abs_of_nonneg (le_trans (by positivity) hi2_lo)]
            calc
              (1 / 3500 : ℝ) * (1 / 308 : ℝ) ^ (21 * k)
                ≤ 1 * ((1 / 1750 : ℝ) * (1 / 308 : ℝ) ^ (21 * k)) := by linarith [show (0 : ℝ) ≤ (1 / 308 : ℝ) ^ (21 * k) by positivity]
              _ ≤ |(q₂ : ℝ)| * padeI2 (21 * k) :=
                  mul_le_mul hq2_one hi2_lo (by positivity) (by positivity)
          · have hq1_one : (1 : ℝ) ≤ |(q₁ : ℝ)| := by
              have : (1 : ℤ) ≤ |q₁| := Int.one_le_abs hq1_zero
              exact_mod_cast this
            have hq1R_ne : (q₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq1_zero
            obtain ⟨_, _, hi1_20_lo, hi2_20_lo, _⟩ := hm_bounds (20 * k)
              (Nat.mul_le_mul_left 20 hk_ge_K0)
            obtain ⟨_, _, hi1_21_lo, hi2_21_lo, _⟩ := hm_bounds (21 * k) (by
              have := Nat.mul_le_mul_left 20 hk_ge_K0; omega)
            have hi1_20_pos : 0 < padeI1 (20 * k) := lt_of_lt_of_le (by positivity) hi1_20_lo
            have hi2_20_pos : 0 < padeI2 (20 * k) := lt_of_lt_of_le (by positivity) hi2_20_lo
            have hi1_21_pos : 0 < padeI1 (21 * k) := lt_of_lt_of_le (by positivity) hi1_21_lo
            have hi2_21_pos : 0 < padeI2 (21 * k) := lt_of_lt_of_le (by positivity) hi2_21_lo
            have hratio_lt := hK₁ k (le_trans (le_max_left K₁ (N₀ + 1)) hk_ge_K0)
            rcases two_index_ratio_noncancellation (z := (q₂ : ℝ) / (q₁ : ℝ))
                (div_pos hi2_20_pos hi1_20_pos) (div_pos hi2_21_pos hi1_21_pos) hratio_lt with hcase1 | hcase2
            · refine ⟨20 * k, le_rfl, by omega, r₁, hr_bound_of (20 * k) r₁ le_rfl (by omega) hr₁_up, ?_⟩
              have hfac : (q₁ : ℝ) * padeI1 (20 * k) + (q₂ : ℝ) * padeI2 (20 * k) =
                  (q₁ : ℝ) * padeI1 (20 * k) *
                    (1 + ((q₂ : ℝ) / (q₁ : ℝ)) * (padeI2 (20 * k) / padeI1 (20 * k))) := by
                field_simp [hq1R_ne, hi1_20_pos.ne']
              rw [← abs_mul, h_id1, hfac, abs_mul, abs_mul, abs_of_pos hi1_20_pos]
              have hpow_mono : (1 / 308 : ℝ) ^ (21 * k) ≤ (1 / 308 : ℝ) ^ (20 * k) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              calc
                (1 / 3500 : ℝ) * (1 / 308 : ℝ) ^ (21 * k)
                  ≤ (1 / 3500 : ℝ) * (1 / 308 : ℝ) ^ (20 * k) :=
                    mul_le_mul_of_nonneg_left hpow_mono (by norm_num)
                _ = 1 * ((1 / 1750 : ℝ) * (1 / 308 : ℝ) ^ (20 * k)) * (1 / 2) := by ring
                _ ≤ |(q₁ : ℝ)| * padeI1 (20 * k) *
                      |1 + ((q₂ : ℝ) / (q₁ : ℝ)) * (padeI2 (20 * k) / padeI1 (20 * k))| :=
                    mul_le_mul (mul_le_mul hq1_one hi1_20_lo (by positivity) (by positivity))
                      hcase1 (by norm_num) (by positivity)
            · refine ⟨21 * k, by omega, le_rfl, r₂, hr_bound_of (21 * k) r₂ (by omega) le_rfl hr₂_up, ?_⟩
              have hfac : (q₁ : ℝ) * padeI1 (21 * k) + (q₂ : ℝ) * padeI2 (21 * k) =
                  (q₁ : ℝ) * padeI1 (21 * k) *
                    (1 + ((q₂ : ℝ) / (q₁ : ℝ)) * (padeI2 (21 * k) / padeI1 (21 * k))) := by
                field_simp [hq1R_ne, hi1_21_pos.ne']
              rw [← abs_mul, h_id2, hfac, abs_mul, abs_mul, abs_of_pos hi1_21_pos]
              calc
                (1 / 3500 : ℝ) * (1 / 308 : ℝ) ^ (21 * k)
                  = 1 * ((1 / 1750 : ℝ) * (1 / 308 : ℝ) ^ (21 * k)) * (1 / 2) := by ring
                _ ≤ |(q₁ : ℝ)| * padeI1 (21 * k) *
                      |1 + ((q₂ : ℝ) / (q₁ : ℝ)) * (padeI2 (21 * k) / padeI1 (21 * k))| :=
                    mul_le_mul (mul_le_mul hq1_one hi1_21_lo (by positivity) (by positivity))
                      hcase2 (by norm_num) (by positivity)
    obtain ⟨m_tilde, _, _, r, hr_up, hrΛ_lo⟩ := hex_good
    have hr_pos : 0 < |(r : ℝ)| := by
      by_contra hr0
      have h0 : |(r : ℝ)| = 0 := le_antisymm (not_lt.mp hr0) (abs_nonneg _)
      rw [h0, zero_mul] at hrΛ_lo
      have : (0 : ℝ) < (1 / 3500 : ℝ) * (1 / 308 : ℝ) ^ (21 * k) := by positivity
      linarith
    have hexp6 : ((105000000000 : ℝ) * 308) ^ (21 * k) ≤
        (((289 : ℝ) ^ 20 * 10) ^ 6) * (v : ℝ) ^ 6 := by
      have hnum6 : ((105000000000 : ℝ) * 308) ^ 21 ≤ (289 : ℝ) ^ 120 := by norm_num
      calc
        ((105000000000 : ℝ) * 308) ^ (21 * k)
          = (((105000000000 : ℝ) * 308) ^ 21) ^ k := pow_mul _ 21 k
        _ ≤ ((289 : ℝ) ^ 120) ^ k := pow_le_pow_left₀ (by positivity) hnum6 k
        _ = ((289 : ℝ) ^ (20 * k)) ^ 6 := by
            rw [← pow_mul, ← pow_mul]; congr 1; omega
        _ ≤ (((289 : ℝ) ^ 20 * 10) * (v : ℝ)) ^ 6 :=
            pow_le_pow_left₀ (by positivity) hk_pow_upper 6
        _ = (((289 : ℝ) ^ 20 * 10) ^ 6) * (v : ℝ) ^ 6 := mul_pow _ _ 6
    have hΛ_ge : (1 / 4375 : ℝ) / ((((289 : ℝ) ^ 20 * 10) ^ 6) * (v : ℝ) ^ 6) ≤ |Λ| := by
      have h1 : (1 / 3500 : ℝ) ≤ |Λ| * ((5 / 4 : ℝ) * ((105000000000 : ℝ) * 308) ^ (21 * k)) := by
        have hmul := mul_le_mul_of_nonneg_right hrΛ_lo (show (0 : ℝ) ≤ (308 : ℝ) ^ (21 * k) by positivity)
        have hcancel : (1 / 308 : ℝ) ^ (21 * k) * (308 : ℝ) ^ (21 * k) = 1 := by
          rw [← mul_pow]; norm_num
        rw [mul_assoc, hcancel, mul_one] at hmul
        calc
          (1 / 3500 : ℝ) ≤ |(r : ℝ)| * |Λ| * (308 : ℝ) ^ (21 * k) := hmul
          _ = |Λ| * (|(r : ℝ)| * (308 : ℝ) ^ (21 * k)) := by ring
          _ ≤ |Λ| * ((5 / 4 : ℝ) * (105000000000 : ℝ) ^ (21 * k) * (308 : ℝ) ^ (21 * k)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hr_up (by positivity)) (abs_nonneg Λ)
          _ = |Λ| * ((5 / 4 : ℝ) * ((105000000000 : ℝ) * 308) ^ (21 * k)) := by
              rw [mul_pow]; ring
      have h2 : (1 / 4375 : ℝ) ≤
          |Λ| * ((((289 : ℝ) ^ 20 * 10) ^ 6) * (v : ℝ) ^ 6) := by
        have h1' : (1 / 4375 : ℝ) ≤ |Λ| * ((105000000000 : ℝ) * 308) ^ (21 * k) := by
          linarith
        exact h1'.trans (mul_le_mul_of_nonneg_left hexp6 (abs_nonneg Λ))
      rw [div_le_iff₀ (by positivity)]
      exact h2
    have hdiff_abs : |Λ| / Real.log 2 = |(v : ℝ) * θ - (u : ℝ)| := by
      rw [← hΛ_eq, abs_mul, abs_of_pos hlog2_pos, mul_div_cancel_right₀ _ hlog2_pos.ne']
    rw [← hdiff_abs]
    calc
      c₀ / (v : ℝ) ^ 6
        ≤ ((1 / (4375 * Real.log 2)) / (((289 : ℝ) ^ 20 * 10) ^ 6)) / (v : ℝ) ^ 6 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ((1 / 4375 : ℝ) / ((((289 : ℝ) ^ 20 * 10) ^ 6) * (v : ℝ) ^ 6)) / Real.log 2 := by
          field_simp [hlog2_pos.ne']
      _ ≤ |Λ| / Real.log 2 := div_le_div_of_nonneg_right hΛ_ge hlog2_pos.le

/-!
## 7. Irrationality of `log(3/2) / log 2` & Extension to All `v ≥ 1`
-/

lemma theta_sub_int_ne_zero {v : ℕ} (hv : 1 ≤ v) (u : ℤ) :
    (v : ℝ) * (Real.log (3 / 2) / Real.log 2) - (u : ℝ) ≠ 0 := by
  intro hzero
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 : (v : ℝ) * Real.log (3 / 2) = (u : ℝ) * Real.log 2 := by
    have := congr_arg (fun x : ℝ ↦ x * Real.log 2) hzero
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hlog2, zero_mul] at this
    linarith
  have hl32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [hl32] at h1
  have h2 : (v : ℝ) * Real.log 3 = ((u + (v : ℤ) : ℤ) : ℝ) * Real.log 2 := by
    push_cast; linarith
  have huv_pos : (0 : ℤ) < u + (v : ℤ) := by
    have hposR : (0 : ℝ) < ((u + (v : ℤ) : ℤ) : ℝ) * Real.log 2 := by
      rw [← h2]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by norm_num))
    have : (0 : ℝ) < ((u + (v : ℤ) : ℤ) : ℝ) :=
      pos_of_mul_pos_left hposR (Real.log_pos (by norm_num)).le
    exact_mod_cast this
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le huv_pos.le
  rw [hk, Int.cast_natCast, ← Real.log_pow, ← Real.log_pow] at h2
  have hexp := congr_arg Real.exp h2
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  have hnat : 3 ^ v = 2 ^ k := by exact_mod_cast hexp
  have hdvd3 : 3 ∣ 3 ^ v := dvd_pow_self 3 (by omega)
  rw [hnat] at hdvd3
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd3
  omega

lemma min_dist_int_pos (v : ℕ) (hv : 1 ≤ v) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ u : ℤ, δ ≤ |(v : ℝ) * (Real.log (3 / 2) / Real.log 2) - (u : ℝ)| := by
  set y : ℝ := (v : ℝ) * (Real.log (3 / 2) / Real.log 2)
  let δ : ℝ := min |y - (⌊y⌋ : ℝ)| |y - ((⌊y⌋ + 1 : ℤ) : ℝ)|
  have h1 : 0 < |y - (⌊y⌋ : ℝ)| := abs_pos.mpr (theta_sub_int_ne_zero hv ⌊y⌋)
  have h2 : 0 < |y - ((⌊y⌋ + 1 : ℤ) : ℝ)| := abs_pos.mpr (theta_sub_int_ne_zero hv (⌊y⌋ + 1))
  refine ⟨δ, lt_min h1 h2, fun u ↦ ?_⟩
  by_cases hu : u ≤ ⌊y⌋
  · have huR : (u : ℝ) ≤ (⌊y⌋ : ℝ) := mod_cast hu
    have hfy : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
    calc
      δ ≤ |y - (⌊y⌋ : ℝ)| := min_le_left _ _
      _ = y - (⌊y⌋ : ℝ) := abs_of_nonneg (by linarith)
      _ ≤ y - (u : ℝ) := by linarith
      _ = |y - (u : ℝ)| := (abs_of_nonneg (by linarith)).symm
  · have hu1 : ⌊y⌋ + 1 ≤ u := by omega
    have huR : ((⌊y⌋ + 1 : ℤ) : ℝ) ≤ (u : ℝ) := mod_cast hu1
    have hfy : y < ((⌊y⌋ + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one y
    calc
      δ ≤ |y - ((⌊y⌋ + 1 : ℤ) : ℝ)| := min_le_right _ _
      _ = ((⌊y⌋ + 1 : ℤ) : ℝ) - y := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      _ ≤ (u : ℝ) - y := by linarith
      _ = |y - (u : ℝ)| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]

lemma finite_range_irrationality_bound (V₀ : ℕ) :
    ∃ c_fin : ℝ, 0 < c_fin ∧
      ∀ v : ℕ, 1 ≤ v → v < V₀ → ∀ u : ℤ,
        c_fin / ((v : ℝ) ^ 6) ≤ |(v : ℝ) * (Real.log (3 / 2) / Real.log 2) - (u : ℝ)| := by
  induction V₀ with
  | zero =>
      exact ⟨1, zero_lt_one, fun v _ hv _ ↦ by omega⟩
  | succ V ih =>
      obtain ⟨c_prev, hc_prev_pos, hprev⟩ := ih
      by_cases hV : 1 ≤ V
      · obtain ⟨δ, hδ_pos, hδ⟩ := min_dist_int_pos V hV
        have hV6_pos : (0 : ℝ) < (V : ℝ) ^ 6 := pow_pos (Nat.cast_pos.mpr (by omega)) 6
        refine ⟨min c_prev (δ * (V : ℝ) ^ 6),
          lt_min hc_prev_pos (mul_pos hδ_pos hV6_pos), fun v hv1 hlt u ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hv_lt | hveq
        · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
            (hprev v hv1 hv_lt u)
        · subst hveq
          calc
            min c_prev (δ * (v : ℝ) ^ 6) / (v : ℝ) ^ 6
              ≤ (δ * (v : ℝ) ^ 6) / (v : ℝ) ^ 6 :=
                div_le_div_of_nonneg_right (min_le_right _ _) hV6_pos.le
            _ = δ := mul_div_cancel_right₀ δ hV6_pos.ne'
            _ ≤ |(v : ℝ) * (Real.log (3 / 2) / Real.log 2) - (u : ℝ)| := hδ u
      · refine ⟨c_prev, hc_prev_pos, fun v hv1 hlt _ ↦ by omega⟩

end Log2Log3Aux

/-- **Effective Polynomial Irrationality Measure for `log(3/2) / log 2` (Exponent `6`):**
There exists an explicit constant `c₁ > 0` such that for every integer `v ≥ 1` and every `u ∈ ℤ`,
`c₁ / v ^ 6 ≤ |v * (log (3 / 2) / log 2) - u|`. -/
theorem irrationality_measure_log2_three_halves :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (v : ℕ) (u : ℤ), 1 ≤ v →
        c₁ / (v : ℝ) ^ (6 : ℝ) ≤ |(v : ℝ) * (Real.log (3 / 2) / Real.log 2) - (u : ℝ)| := by
  obtain ⟨V₀, c₀, _, hc₀_pos, h_large⟩ := Log2Log3Aux.large_v_irrationality_measure
  obtain ⟨c_fin, hc_fin_pos, h_small⟩ := Log2Log3Aux.finite_range_irrationality_bound V₀
  refine ⟨min c₀ c_fin, lt_min hc₀_pos hc_fin_pos, fun v u hv ↦ ?_⟩
  have hrpow : (v : ℝ) ^ (6 : ℝ) = (v : ℝ) ^ (6 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (v : ℝ) 6
  rw [hrpow]
  by_cases hge : V₀ ≤ v
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans (h_large v u hge)
  · exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (h_small v hv (not_le.mp hge) u)

/-- **Existential-Exponent Irrationality Measure for `log(3/2) / log 2`:**
Corollary packaging `irrationality_measure_log2_three_halves` with existential exponent `κ > 0`
for downstream consumers (`UpperBound.lean`). -/
theorem irrationality_measure_log2_three_halves_pow :
    ∃ c₁ κ : ℝ, 0 < c₁ ∧ 0 < κ ∧
      ∀ (v : ℕ) (u : ℤ), 1 ≤ v →
        c₁ / (v : ℝ) ^ κ ≤ |(v : ℝ) * (Real.log (3 / 2) / Real.log 2) - (u : ℝ)| := by
  obtain ⟨c₁, hc₁, h⟩ := irrationality_measure_log2_three_halves
  exact ⟨c₁, 6, hc₁, by norm_num, h⟩

end Erdos381
