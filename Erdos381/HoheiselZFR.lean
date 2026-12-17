module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# Littlewood's Zero-Free Region and Borel–Carathéodory Bounds on `ζ' / ζ`

This self-contained stock-Mathlib module establishes Sub-block A of Hoheisel's Short-Interval
Prime Theorem:

1. **First-Order Euler–Maclaurin Continuation of `riemannZeta` (`0 < s.re`, `s ≠ 1`):**
   Exact representation `riemannZeta_eulerMaclaurin` truncating at any `N ≥ 1` with remainder
   bounded by `‖s‖ * (N : ℝ) ^ (-s.re) / s.re`.
2. **Kusmin–Landau Monotone/Antitone Phase Inequality & Abel Summation:**
   `norm_sum_exp_le_of_monotone_diff` and `norm_sum_exp_le_of_antitone_diff`, yielding the
   approximate functional equation `‖riemannZeta s - ∑ n ∈ Icc 1 ⌊|s.im| / 3⌋₊, n ^ (-s)‖ ≤ O(1)`
   uniformly on `3 / 4 ≤ s.re ≤ 2`, `16 ≤ |s.im|`.
3. **Inductive `k`-Fold Weyl–Van der Corput Exponential Sum Engine & Near-`1` Sub-Convexity:**
   `weyl_differencing_step`, `weyl_iterated_bound`, `van_der_corput_kth_deriv`, and
   `norm_riemannZeta_near_one_le`.
4. **Landau's `BorelCaratheodory` Logarithmic-Derivative & Local Zero-Count Lemma:**
   Elementary `dslope` Blaschke factorization + holomorphic logarithm via Morera's disk primitive
   `DifferentiableOn.isExactOn_ball` + `Complex.borelCaratheodory_zero` + Cauchy's derivative bound,
   yielding `landau_logDeriv_decomposition`, `norm_logDeriv_riemannZeta_le_of_dist_zeros`, and
   `littlewood_zero_free_region`.
-/

@[expose] public noncomputable section

open Complex Finset Filter MeasureTheory Metric Real Set
open scoped Topology ComplexConjugate Interval ArithmeticFunction.vonMangoldt LSeries.notation

namespace Erdos381

/-!
## 1. First-Order Euler–Maclaurin Continuation of `riemannZeta` on `0 < s.re`
-/

/-- The `n`-th Euler–Maclaurin remainder integral `∫ x in n..(n + 1), (x - n) * x ^ (-(s + 1))`. -/
def zetaEMTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), ((x - (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

/-- The tail `∑' k : ℕ, zetaEMTerm (N + k) s` of the Euler–Maclaurin remainder starting at `N`. -/
def zetaEMTail (N : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, zetaEMTerm (N + k) s

private lemma hasDerivAt_cpow_neg_add_one {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-(w + 1)))
      (-(Complex.log (x : ℂ)) * (x : ℂ) ^ (-(s + 1))) s := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1 : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) s :=
    ((hasDerivAt_id s).add_const (1 : ℂ)).fun_neg
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.const_cpow (Or.inl hx0)

/-- Each Euler–Maclaurin integral `zetaEMTerm n` (`1 ≤ n`) is an entire function of `s : ℂ`. -/
theorem differentiable_zetaEMTerm {n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℂ (zetaEMTerm n) := by
  intro s₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let F : ℂ → ℝ → ℂ := fun s x => ((x - (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s x =>
    ((x - (n : ℝ) : ℝ) : ℂ) * (-(Complex.log (x : ℂ)) * (x : ℂ) ^ (-(s + 1)))
  let B : ℝ := (Real.log ((n : ℝ) + 1) + 1) * ((n : ℝ) + 1) ^ (|s₀.re| + 2)
  have huIoc : ∀ x ∈ Ι (n : ℝ) ((n : ℝ) + 1), (n : ℝ) < x ∧ x ≤ (n : ℝ) + 1 := by
    intro x hx
    rwa [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hx
  have hsub_uIoc : Ι (n : ℝ) ((n : ℝ) + 1) ⊆ Icc (n : ℝ) ((n : ℝ) + 1) := by
    rw [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)]
    exact Ioc_subset_Icc_self
  have hcontF : ∀ s : ℂ, ContinuousOn (F s) (Icc (n : ℝ) ((n : ℝ) + 1)) := by
    intro s
    refine ContinuousOn.mul (by fun_prop) ?_
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    exact (Complex.continuousAt_ofReal_cpow_const x (-(s + 1))
      (Or.inr hx_pos.ne')).continuousWithinAt
  have hcontF' : ContinuousOn (F' s₀) (Icc (n : ℝ) ((n : ℝ) + 1)) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ ?_)
    · have hcont_log : ContinuousOn (fun x : ℝ => -((Real.log x : ℝ) : ℂ))
          (Icc (n : ℝ) ((n : ℝ) + 1)) := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
        exact ((Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log hx_pos.ne')).neg).continuousWithinAt
      refine hcont_log.congr fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      simp [Complex.ofReal_log hx_pos.le]
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      exact (Complex.continuousAt_ofReal_cpow_const x (-(s₀ + 1))
        (Or.inr hx_pos.ne')).continuousWithinAt
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := s₀) (s := Metric.ball s₀ 1) (bound := fun _ => B)
    (a := (n : ℝ)) (b := (n : ℝ) + 1) (μ := volume)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s =>
      ((hcontF s).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono hsub_uIoc le_rfl))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (hcontF s₀).integrableOn_Icc)
    ((hcontF'.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono hsub_uIoc le_rfl))
    (Eventually.of_forall fun x hx s hs => by
      obtain ⟨hx1, hx2⟩ := huIoc x hx
      have hx_pos : 0 < x := lt_trans hn_pos hx1
      have hx_ge_one : 1 ≤ x := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hsub : ‖((x - (n : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) + 1 := by
        have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
        linarith
      have hlog : ‖-(Complex.log (x : ℂ))‖ ≤ Real.log ((n : ℝ) + 1) + 1 := by
        rw [norm_neg, ← Complex.ofReal_log hx_pos.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hx_ge_one)]
        linarith [Real.log_le_log hx_pos hx2]
      have hpow : ‖(x : ℂ) ^ (-(s + 1))‖ ≤ ((n : ℝ) + 1) ^ (|s₀.re| + 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        have hs_re : (-(s + 1)).re ≤ |s₀.re| + 2 := by
          have hdist : |s.re - s₀.re| < 1 :=
            (Complex.abs_re_le_norm (s - s₀)).trans_lt (mem_ball_iff_norm.mp hs)
          simp only [neg_re, add_re, one_re]
          linarith [abs_lt.mp hdist, neg_abs_le s₀.re]
        calc x ^ (-(s + 1)).re
            ≤ x ^ (|s₀.re| + 2) := Real.rpow_le_rpow_of_exponent_le hx_ge_one hs_re
          _ ≤ ((n : ℝ) + 1) ^ (|s₀.re| + 2) :=
              Real.rpow_le_rpow hx_pos.le hx2 (by positivity)
      calc ‖F' s x‖
          = ‖((x - (n : ℝ) : ℝ) : ℂ)‖ * (‖-(Complex.log (x : ℂ))‖ * ‖(x : ℂ) ^ (-(s + 1))‖) := by
            simp only [F', norm_mul]
        _ ≤ 1 * ((Real.log ((n : ℝ) + 1) + 1) * ((n : ℝ) + 1) ^ (|s₀.re| + 2)) :=
            mul_le_mul hsub (mul_le_mul hlog hpow (norm_nonneg _) hlog_nn) (by positivity) zero_le_one
        _ = B := one_mul _)
    intervalIntegrable_const
    (Eventually.of_forall fun x hx s _ => by
      obtain ⟨hx1, _⟩ := huIoc x hx
      exact (hasDerivAt_cpow_neg_add_one (lt_trans hn_pos hx1) s).const_mul _)
  exact hderiv.2.differentiableAt

/-- Uniform telescoping domination of `zetaEMTerm n s` whenever `0 < σ ≤ s.re` and `1 ≤ n`. -/
theorem norm_zetaEMTerm_le_of_re_ge {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    {s : ℂ} (hs : σ ≤ s.re) :
    ‖zetaEMTerm n s‖ ≤ ((n : ℝ) ^ (-σ) - ((n : ℝ) + 1) ^ (-σ)) / σ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h0 : (0 : ℝ) ∉ Set.uIcc (n : ℝ) ((n : ℝ) + 1) := notMem_uIcc_of_lt hn_pos (by linarith)
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(σ + 1))) volume (n : ℝ) ((n : ℝ) + 1) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have hbound : ∀ᵐ x : ℝ ∂volume, x ∈ Ioc (n : ℝ) ((n : ℝ) + 1) →
      ‖((x - (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ ≤ x ^ (-(σ + 1)) := by
    refine Eventually.of_forall fun x hx => ?_
    have hx_pos : 0 < x := lt_trans hn_pos hx.1
    have hx_ge_one : 1 ≤ x := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [hx.1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1]),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hsub : x - (n : ℝ) ≤ 1 := by linarith [hx.2]
    have hexp : (-(s + 1)).re ≤ -(σ + 1) := by
      simp only [neg_re, add_re, one_re]
      linarith
    calc (x - (n : ℝ)) * x ^ (-(s + 1)).re
        ≤ 1 * x ^ (-(σ + 1)) :=
          mul_le_mul hsub (Real.rpow_le_rpow_of_exponent_le hx_ge_one hexp)
            (Real.rpow_nonneg hx_pos.le _) zero_le_one
      _ = x ^ (-(σ + 1)) := one_mul _
  calc ‖zetaEMTerm n s‖
      ≤ ∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), x ^ (-(σ + 1)) :=
        intervalIntegral.norm_integral_le_of_norm_le hle hbound hint
    _ = (((n : ℝ) + 1) ^ (-(σ + 1) + 1) - (n : ℝ) ^ (-(σ + 1) + 1)) / (-(σ + 1) + 1) :=
        integral_rpow (Or.inr ⟨by linarith, h0⟩)
    _ = ((n : ℝ) ^ (-σ) - ((n : ℝ) + 1) ^ (-σ)) / σ := by
        have h1 : -(σ + 1) + 1 = -σ := by ring
        rw [h1]
        field_simp [hσ.ne']
        ring

/-- Telescoping norm bound on `zetaEMTerm n s` for `1 ≤ n` and `0 < s.re`. -/
theorem norm_zetaEMTerm_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖zetaEMTerm n s‖ ≤ ((n : ℝ) ^ (-s.re) - ((n : ℝ) + 1) ^ (-s.re)) / s.re :=
  norm_zetaEMTerm_le_of_re_ge hn hs le_rfl

private lemma hasSum_telescoping_rpow_sub {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun k : ℕ => (((N + k : ℕ) : ℝ) ^ (-σ) - (((N + k : ℕ) : ℝ) + 1) ^ (-σ)) / σ)
      ((N : ℝ) ^ (-σ) / σ) := by
  have hnonneg : ∀ k : ℕ,
      0 ≤ (((N + k : ℕ) : ℝ) ^ (-σ) - (((N + k : ℕ) : ℝ) + 1) ^ (-σ)) / σ := by
    intro k
    refine div_nonneg (sub_nonneg.mpr ?_) hσ.le
    have hpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + k by omega)
    exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ K : ℕ,
      (∑ k ∈ Finset.range K,
        ((((N + k : ℕ) : ℝ) ^ (-σ) - (((N + k : ℕ) : ℝ) + 1) ^ (-σ)) / σ)) =
      ((N : ℝ) ^ (-σ) - ((N + K : ℕ) : ℝ) ^ (-σ)) / σ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : (((N + K : ℕ) : ℝ) + 1) = ((N + (K + 1) : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      ring
  simp_rw [hsum]
  have htend : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ) ^ (-σ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-σ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hσ
    have h2 : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_add] using tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop
    exact h1.comp h2
  simpa using (tendsto_const_nhds.sub htend).div_const σ

/-- The Euler–Maclaurin tail `zetaEMTail N` (`1 ≤ N`) is holomorphic on `{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_zetaEMTail {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (zetaEMTail N) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  have hσ₀ : 0 < s₀.re / 2 := by linarith
  let U : Set ℂ := {s : ℂ | s₀.re / 2 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_mem : s₀ ∈ U := by
    change s₀.re / 2 < s₀.re
    linarith
  have hdiffU : DifferentiableOn ℂ (zetaEMTail N) U := by
    refine differentiableOn_tsum_of_summable_norm
      (hasSum_telescoping_rpow_sub hN hσ₀).summable
      (fun k => (differentiable_zetaEMTerm (by omega : 1 ≤ N + k)).differentiableOn)
      hU_open (fun k w hw => ?_)
    exact norm_zetaEMTerm_le_of_re_ge (by omega) hσ₀ (le_of_lt hw)
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀_mem)).differentiableWithinAt

/-- Global Euler–Maclaurin tail bound: for `1 ≤ N` and `0 < s.re`,
`‖zetaEMTail N s‖ ≤ (N : ℝ) ^ (-s.re) / s.re`. -/
theorem norm_zetaEMTail_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    ‖zetaEMTail N s‖ ≤ (N : ℝ) ^ (-s.re) / s.re := by
  have htsum := hasSum_telescoping_rpow_sub hN hs
  have hnorm_le : ∀ k : ℕ,
      ‖zetaEMTerm (N + k) s‖ ≤
        ((((N + k : ℕ) : ℝ) ^ (-s.re) - (((N + k : ℕ) : ℝ) + 1) ^ (-s.re)) / s.re) :=
    fun k => norm_zetaEMTerm_le (by omega) hs
  have hsum_norm : Summable (fun k : ℕ => ‖zetaEMTerm (N + k) s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le htsum.summable
  calc ‖zetaEMTail N s‖
      ≤ ∑' k : ℕ, ‖zetaEMTerm (N + k) s‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, ((((N + k : ℕ) : ℝ) ^ (-s.re) - (((N + k : ℕ) : ℝ) + 1) ^ (-s.re)) / s.re) :=
        hsum_norm.tsum_le_tsum hnorm_le htsum.summable
    _ = (N : ℝ) ^ (-s.re) / s.re := htsum.tsum_eq

private lemma zetaEMTerm_ofReal {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    zetaEMTerm n (r : ℂ) = (ZetaAsymptotics.term n r : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [zetaEMTerm, ZetaAsymptotics.term, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hx
  have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
  have hpow : (x : ℂ) ^ (-((r : ℂ) + 1)) = (((x ^ (r + 1))⁻¹ : ℝ) : ℂ) := by
    rw [show -((r : ℂ) + 1) = ((-(r + 1) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hx_pos.le, Real.rpow_neg hx_pos.le]
  rw [hpow, Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv]

private lemma real_eulerMaclaurin_eq {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 1 < r) :
    (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ r) =
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-r)) + (N : ℝ) ^ (1 - r) / (r - 1) -
        r * (∑' k : ℕ, ZetaAsymptotics.term (N + k) r) := by
  have hr0 : r ≠ 0 := by linarith
  have hr1 : r - 1 ≠ 0 := by linarith
  have hfin : ∀ K : ℕ,
      r * (∑ k ∈ Finset.range K, ZetaAsymptotics.term (N + k) r) =
        1 / ((r - 1) * (N : ℝ) ^ (r - 1)) - 1 / ((r - 1) * ((N + K : ℕ) : ℝ) ^ (r - 1)) -
          ∑ k ∈ Finset.range K, 1 / (((N + k : ℕ) : ℝ) + 1) ^ r := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ,
        ZetaAsymptotics.term_of_lt (by omega : 0 < N + K) hr]
      set m : ℝ := ((N + K : ℕ) : ℝ)
      have hm_pos : 0 < m := by
        dsimp [m]
        exact_mod_cast (show 0 < N + K by omega)
      have hm1_pos : 0 < m + 1 := by linarith
      have hcast : ((N + (K + 1) : ℕ) : ℝ) = m + 1 := by
        dsimp [m]
        push_cast
        ring
      rw [hcast]
      have hmr : m * (1 / m ^ r) = 1 / m ^ (r - 1) := by
        have h1 : m * (1 / m ^ r) = m ^ (1 : ℝ) * m ^ (-r) := by
          rw [Real.rpow_one, Real.rpow_neg hm_pos.le, one_div]
        rw [h1, ← Real.rpow_add hm_pos, show (1 : ℝ) + -r = -(r - 1) by ring,
          Real.rpow_neg hm_pos.le, one_div]
      have hm1r : m * (1 / (m + 1) ^ r) = 1 / (m + 1) ^ (r - 1) - 1 / (m + 1) ^ r := by
        have hsplit : m * (1 / (m + 1) ^ r) = (m + 1) * (1 / (m + 1) ^ r) - 1 / (m + 1) ^ r := by ring
        rw [hsplit]
        congr 1
        have h1 : (m + 1) * (1 / (m + 1) ^ r) = (m + 1) ^ (1 : ℝ) * (m + 1) ^ (-r) := by
          rw [Real.rpow_one, Real.rpow_neg hm1_pos.le, one_div]
        rw [h1, ← Real.rpow_add hm1_pos, show (1 : ℝ) + -r = -(r - 1) by ring,
          Real.rpow_neg hm1_pos.le, one_div]
      calc 1 / ((r - 1) * (N : ℝ) ^ (r - 1)) - 1 / ((r - 1) * m ^ (r - 1)) -
            (∑ k ∈ Finset.range K, 1 / (((N + k : ℕ) : ℝ) + 1) ^ r) +
            r * (1 / (r - 1) * (1 / m ^ (r - 1) - 1 / (m + 1) ^ (r - 1)) -
              m / r * (1 / m ^ r - 1 / (m + 1) ^ r))
          = 1 / ((r - 1) * (N : ℝ) ^ (r - 1)) - 1 / ((r - 1) * m ^ (r - 1)) -
            (∑ k ∈ Finset.range K, 1 / (((N + k : ℕ) : ℝ) + 1) ^ r) +
            ((r / (r - 1)) * (1 / m ^ (r - 1) - 1 / (m + 1) ^ (r - 1)) -
              (m * (1 / m ^ r) - m * (1 / (m + 1) ^ r))) := by
            congr 1
            field_simp [hr0]
        _ = 1 / ((r - 1) * (N : ℝ) ^ (r - 1)) - 1 / ((r - 1) * (m + 1) ^ (r - 1)) -
            ((∑ k ∈ Finset.range K, 1 / (((N + k : ℕ) : ℝ) + 1) ^ r) + 1 / (m + 1) ^ r) := by
            rw [hmr, hm1r]
            field_simp [hr1]
            ring
  have hterm_hasSum : HasSum (fun k : ℕ => ZetaAsymptotics.term (N + k) r)
      (∑' k : ℕ, ZetaAsymptotics.term (N + k) r) := by
    have hsumm : Summable (fun m : ℕ => ZetaAsymptotics.term (m + 1) r) := by
      refine Summable.of_nonneg_of_le (fun m => ZetaAsymptotics.term_nonneg (m + 1) r)
        (fun m => ?_) ZetaAsymptotics.term_tsum_one.summable
      rw [ZetaAsymptotics.term, ZetaAsymptotics.term]
      simp_rw [intervalIntegral.integral_of_le (by linarith : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1)]
      refine setIntegral_mono_on
        ((ZetaAsymptotics.term_welldef m.succ_pos (by linarith : (0 : ℝ) < r)).1)
        ((ZetaAsymptotics.term_welldef m.succ_pos zero_lt_one).1)
        measurableSet_Ioc fun x hx => ?_
      have hx1 : 1 ≤ x := le_trans (by exact_mod_cast Nat.succ_pos m) hx.1.le
      exact div_le_div_of_nonneg_left (by linarith [hx.1]) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hshift : (fun k : ℕ => ZetaAsymptotics.term (N + k) r) =
        (fun k : ℕ => ZetaAsymptotics.term ((k + (N - 1)) + 1) r) := by
      ext k
      congr 1
      omega
    rw [hshift]
    exact ((summable_nat_add_iff (N - 1)).mpr hsumm).hasSum
  have hpseries : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ r) := by
    exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hr)
  have htend_lhs : Tendsto
      (fun K : ℕ => r * (∑ k ∈ Finset.range K, ZetaAsymptotics.term (N + k) r))
      atTop (𝓝 (r * ∑' k : ℕ, ZetaAsymptotics.term (N + k) r)) :=
    (hterm_hasSum.tendsto_sum_nat).const_mul r
  have htend_decay : Tendsto
      (fun K : ℕ => 1 / ((r - 1) * ((N + K : ℕ) : ℝ) ^ (r - 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(r - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h2 : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_add] using tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop
    have h3 := (h1.comp h2).const_mul (1 / (r - 1))
    simp only [mul_zero] at h3
    refine h3.congr fun K => ?_
    have hpos : (0 : ℝ) ≤ ((N + K : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg hpos]
    field_simp [hr1]
  have hsplit_pseries : ∀ K : ℕ,
      (∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 1) ^ r) +
        (∑ k ∈ Finset.range K, 1 / (((N + k : ℕ) : ℝ) + 1) ^ r) =
      ∑ m ∈ Finset.range (N + K), 1 / ((m : ℝ) + 1) ^ r := by
    intro K
    simpa [Nat.cast_add, add_assoc] using (Finset.sum_range_add (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ r) N K).symm
  have htend_tail_pseries : Tendsto
      (fun K : ℕ => ∑ k ∈ Finset.range K, 1 / (((N + k : ℕ) : ℝ) + 1) ^ r)
      atTop (𝓝 ((∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ r) - ∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 1) ^ r)) := by
    have hcomp : Tendsto (fun K : ℕ => ∑ m ∈ Finset.range (N + K), 1 / ((m : ℝ) + 1) ^ r)
        atTop (𝓝 (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ r)) := by
      refine (hpseries.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)).congr fun K => ?_
      simp [Function.comp_apply, add_comm]
    have hsub := hcomp.sub (tendsto_const_nhds (x := ∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 1) ^ r))
    refine hsub.congr fun K => ?_
    rw [← hsplit_pseries K]
    ring
  have htend_rhs : Tendsto
      (fun K : ℕ => 1 / ((r - 1) * (N : ℝ) ^ (r - 1)) - 1 / ((r - 1) * ((N + K : ℕ) : ℝ) ^ (r - 1)) -
        ∑ k ∈ Finset.range K, 1 / (((N + k : ℕ) : ℝ) + 1) ^ r)
      atTop (𝓝 (1 / ((r - 1) * (N : ℝ) ^ (r - 1)) - 0 -
        ((∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ r) - ∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 1) ^ r))) :=
    ((tendsto_const_nhds.sub htend_decay).sub htend_tail_pseries)
  have heq := tendsto_nhds_unique htend_lhs (htend_rhs.congr fun K => (hfin K).symm)
  have hsum_Icc : (∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 1) ^ r) =
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-r) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, show 1 = 0 + 1 from rfl,
      ← Finset.sum_Ico_add (fun n : ℕ => (n : ℝ) ^ (-r)) 0 N 1, Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm_pos : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ) (m : ℝ), Real.rpow_neg hm_pos, one_div]
  have hN_pow : 1 / ((r - 1) * (N : ℝ) ^ (r - 1)) = (N : ℝ) ^ (1 - r) / (r - 1) := by
    have hN_pos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [show 1 - r = -(r - 1) by ring, Real.rpow_neg hN_pos]
    field_simp [hr1]
  rw [hsum_Icc, hN_pow] at heq
  linarith

/-- **First-Order Euler–Maclaurin Formula for `riemannZeta` on `0 < s.re` (`s ≠ 1`):**
For every integer `1 ≤ N` and every `s : ℂ` with `0 < s.re` and `s ≠ 1`,
`riemannZeta s = (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) - s * zetaEMTail N s`. -/
theorem riemannZeta_eulerMaclaurin {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * zetaEMTail N s := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let G : ℂ → ℂ := fun w =>
    (w - 1) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) + (N : ℂ) ^ (1 - w) -
      (w - 1) * (w * zetaEMTail N w)
  have hG_diff : DifferentiableOn ℂ G U := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_diff : DifferentiableOn ℂ (fun w : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) U := by
      refine DifferentiableOn.fun_sum fun n hn => ?_
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
        have := (Finset.mem_Icc.mp hn).1; omega)
      intro w _
      exact (differentiableAt_id.fun_neg.const_cpow (Or.inl hn0)).differentiableWithinAt
    have hpow_diff : DifferentiableOn ℂ (fun w : ℂ => (N : ℂ) ^ (1 - w)) U := by
      intro w _
      exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id
        |>.const_cpow (Or.inl hN0)).differentiableWithinAt
    refine (((differentiableOn_id.sub (differentiableOn_const 1)).mul hsum_diff).add hpow_diff).sub
      ((differentiableOn_id.sub (differentiableOn_const 1)).mul
        (differentiableOn_id.mul (differentiableOn_zetaEMTail hN)))
  have hZ1_an : AnalyticOnNhd ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hreal_eq : ∀ r : ℝ, 1 < r → riemannZeta₁ (r : ℂ) = G (r : ℂ) := by
    intro r hr
    have hr_ne : (r : ℂ) ≠ 1 := by
      intro h
      have : r = 1 := Complex.ofReal_inj.mp (by simpa using h)
      linarith
    have hzeta_r : riemannZeta (r : ℂ) = ((∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ r : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hr), Complex.ofReal_tsum]
      congr 1 with m
      have hm_pos : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow hm_pos]
      push_cast
      rfl
    have htail_r : zetaEMTail N (r : ℂ) = ((∑' k : ℕ, ZetaAsymptotics.term (N + k) r : ℝ) : ℂ) := by
      rw [zetaEMTail, Complex.ofReal_tsum]
      congr 1 with k
      exact zetaEMTerm_ofReal (by omega) r
    have hsum_r : (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(r : ℂ))) =
        ((∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-r) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    have hN_r : (N : ℂ) ^ (1 - (r : ℂ)) = (((N : ℝ) ^ (1 - r) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (Nat.cast_nonneg N)]
    have hZ_eq : riemannZeta (r : ℂ) =
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(r : ℂ))) + (N : ℂ) ^ (1 - (r : ℂ)) / ((r : ℂ) - 1) -
          (r : ℂ) * zetaEMTail N (r : ℂ) := by
      rw [hzeta_r, real_eulerMaclaurin_eq hN hr, hsum_r, hN_r, htail_r]
      push_cast
      rfl
    have hsub_ne : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
    have hZ1 : riemannZeta₁ (r : ℂ) = ((r : ℂ) - 1) * riemannZeta (r : ℂ) := by
      rw [riemannZeta_eq_inv_sub_mul hr_ne, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul]
    rw [hZ1, hZ_eq]
    dsimp [G]
    field_simp [hsub_ne]
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta₁ z = G z := by
    let seq : ℕ → ℂ := fun m => (((2 : ℝ) + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)
    have hseq : Tendsto seq atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun m : ℕ => (2 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 ((2 : ℝ) + 0)) :=
          (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        have h2 := (Complex.continuous_ofReal.tendsto (2 : ℝ)).comp h1
        simpa [seq, Function.comp_def] using h2
      · refine Eventually.of_forall fun m => ?_
        rw [mem_compl_singleton_iff]
        intro h
        have h' : (2 : ℝ) + 1 / ((m : ℝ) + 1) = 2 :=
          Complex.ofReal_inj.mp (by simpa [seq] using h)
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    rw [Filter.Frequently]
    intro hnot
    have hev_not : ∀ᶠ m : ℕ in atTop, ¬ (riemannZeta₁ (seq m) = G (seq m)) := hseq.eventually hnot
    obtain ⟨m, hm⟩ := hev_not.exists
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact hm (hreal_eq ((2 : ℝ) + 1 / ((m : ℝ) + 1)) (by linarith))
  have h2_mem : (2 : ℂ) ∈ U := by simp [U]
  have heq_on := hZ1_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_pre h2_mem hfreq
  have hs_eq : riemannZeta₁ s = G s := heq_on hs
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_inv_sub_mul hs1, hs_eq]
  dsimp [G]
  field_simp [hsub_ne]

/-- Explicit Euler–Maclaurin truncation error bound for `riemannZeta s` (`1 ≤ N`, `0 < s.re`, `s ≠ 1`). -/
theorem norm_riemannZeta_sub_sum_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
      (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ * (N : ℝ) ^ (-s.re) / s.re := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [riemannZeta_eulerMaclaurin hN hs hs1]
  have hrew : (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * zetaEMTail N s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) =
      (N : ℂ) ^ (1 - s) / (s - 1) - s * zetaEMTail N s := by ring
  rw [hrew]
  calc ‖(N : ℂ) ^ (1 - s) / (s - 1) - s * zetaEMTail N s‖
      ≤ ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ + ‖s * zetaEMTail N s‖ := norm_sub_le _ _
    _ = (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ * ‖zetaEMTail N s‖ := by
        rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos,
          sub_re, one_re, norm_mul]
    _ ≤ (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
        gcongr
        exact norm_zetaEMTail_le hN hs
    _ = (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ * (N : ℝ) ^ (-s.re) / s.re := by ring

/-!
## 2. Kusmin–Landau Monotone/Antitone Phase Inequality & Monotone-Weight Abel Summation
-/

/-- Standard unit-circle exponential phase `e(x) = exp(2π i x)`. -/
def expPhase (x : ℝ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * ↑x)

@[simp]
theorem norm_expPhase (x : ℝ) : ‖expPhase x‖ = 1 := by
  have h : (2 * ↑Real.pi * Complex.I * ↑x : ℂ) = ↑(2 * Real.pi * x) * Complex.I := by
    push_cast
    ring
  rw [expPhase, h, Complex.norm_exp_ofReal_mul_I]

theorem expPhase_add (x y : ℝ) : expPhase (x + y) = expPhase x * expPhase y := by
  rw [expPhase, expPhase, expPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expPhase_sub (x y : ℝ) : expPhase (x - y) = expPhase x * conj (expPhase y) := by
  have hconj : conj (expPhase y) = expPhase (-y) := by
    have h1 : (2 * ↑Real.pi * Complex.I * ↑y : ℂ) = ↑(2 * Real.pi * y) * Complex.I := by
      push_cast; ring
    have h2 : (2 * ↑Real.pi * Complex.I * ↑(-y) : ℂ) = ↑(-(2 * Real.pi * y)) * Complex.I := by
      push_cast; ring
    rw [expPhase, expPhase, h1, h2, ← Complex.exp_conj]
    congr 1
    simp [Complex.ext_iff]
  rw [sub_eq_add_neg, expPhase_add, hconj]

theorem conj_expPhase (x : ℝ) : conj (expPhase x) = expPhase (-x) := by
  have := expPhase_sub 0 x
  simpa [expPhase] using this.symm

private def cotPi (x : ℝ) : ℝ :=
  Real.cos (Real.pi * x) / Real.sin (Real.pi * x)

private def klWeight (x : ℝ) : ℂ :=
  (-1 / 2 : ℂ) - (Complex.I / 2) * ↑(cotPi x)

private lemma klWeight_mul_expPhase_sub_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    klWeight x * (expPhase x - 1) = 1 := by
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  have hsin_ne : (Real.sin (Real.pi * x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hexp : expPhase x =
      ↑(Real.cos (2 * (Real.pi * x))) + ↑(Real.sin (2 * (Real.pi * x))) * Complex.I := by
    have h : (2 * ↑Real.pi * Complex.I * ↑x : ℂ) = ↑(2 * (Real.pi * x)) * Complex.I := by
      push_cast; ring
    rw [expPhase, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [klWeight, cotPi, hexp, Real.cos_two_mul, Real.sin_two_mul,
      sub_re, mul_re, div_re, neg_re, one_re, ofReal_re, ofReal_im, I_re, I_im,
      add_re, add_im, sub_im, mul_im, div_im, neg_im, one_im, re_ofNat, im_ofNat,
      Complex.normSq_apply]
    field_simp [hsin_pos.ne']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  · simp only [klWeight, cotPi, hexp, Real.cos_two_mul, Real.sin_two_mul,
      sub_re, mul_re, div_re, neg_re, one_re, ofReal_re, ofReal_im, I_re, I_im,
      add_re, add_im, sub_im, mul_im, div_im, neg_im, one_im, re_ofNat, im_ofNat,
      Complex.normSq_apply]
    field_simp [hsin_pos.ne']
    have hcs : Real.cos (Real.pi * x) *
        (Real.sin (Real.pi * x) ^ 2 + Real.cos (Real.pi * x) ^ 2 - 1) = 0 := by
      rw [Real.sin_sq_add_cos_sq, sub_self, mul_zero]
    linarith

private lemma norm_klWeight {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ‖klWeight x‖ = 1 / (2 * Real.sin (Real.pi * x)) := by
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  have hsq : ‖klWeight x‖ ^ 2 = (1 / (2 * Real.sin (Real.pi * x))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (klWeight x).re = -1 / 2 := by simp [klWeight]
    have him : (klWeight x).im = -cotPi x / 2 := by simp [klWeight]; ring
    rw [hre, him, cotPi]
    field_simp [hsin_pos.ne']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_klWeight_add_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ‖klWeight x + 1‖ = 1 / (2 * Real.sin (Real.pi * x)) := by
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  have hsq : ‖klWeight x + 1‖ ^ 2 = (1 / (2 * Real.sin (Real.pi * x))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (klWeight x + 1).re = 1 / 2 := by simp [klWeight]; norm_num
    have him : (klWeight x + 1).im = -cotPi x / 2 := by simp [klWeight]; ring
    rw [hre, him, cotPi]
    field_simp [hsin_pos.ne']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_klWeight_sub (x y : ℝ) :
    ‖klWeight x - klWeight y‖ = |cotPi x - cotPi y| / 2 := by
  have h : klWeight x - klWeight y = -(Complex.I / 2) * ↑(cotPi x - cotPi y) := by
    simp only [klWeight]
    push_cast
    ring
  rw [h, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs]
  ring

private lemma antitoneOn_cotPi : AntitoneOn cotPi (Ioo (0 : ℝ) 1) := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt cotPi (-Real.pi / Real.sin (Real.pi * x) ^ 2) x := by
    intro x hx
    have hsin_pos : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hc : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * x) * Real.pi) x := hlin.cos
    have hs : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
        (Real.cos (Real.pi * x) * Real.pi) x := hlin.sin
    rw [show cotPi = fun t : ℝ => Real.cos (Real.pi * t) / Real.sin (Real.pi * t) from rfl]
    convert hc.div hs hsin_pos.ne' using 1
    field_simp [hsin_pos.ne']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
  · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    rw [(hderiv x hx).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (sq_nonneg _)

private lemma sin_pi_ge_of_mem {x lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hx0 : lam ≤ x) (hx1 : x ≤ 1 - lam) :
    Real.sin (Real.pi * lam) ≤ Real.sin (Real.pi * x) := by
  by_cases hhalf : x ≤ 1 / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  · rw [show Real.pi * x = Real.pi - Real.pi * (1 - x) by ring, Real.sin_pi_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

private lemma abs_cotPi_le_of_mem {x lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hx0 : lam ≤ x) (hx1 : x ≤ 1 - lam) :
    |cotPi x| ≤ 1 / Real.sin (Real.pi * lam) := by
  have hsin_lam : 0 < Real.sin (Real.pi * lam) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hlam0) (by nlinarith [Real.pi_pos])
  have hsin_le := sin_pi_ge_of_mem hlam0 hlam1 hx0 hx1
  have hsin_x : 0 < Real.sin (Real.pi * x) := lt_of_lt_of_le hsin_lam hsin_le
  rw [cotPi, abs_div, abs_of_pos hsin_x]
  calc |Real.cos (Real.pi * x)| / Real.sin (Real.pi * x)
      ≤ 1 / Real.sin (Real.pi * x) := by
        gcongr
        exact Real.abs_cos_le_one _
    _ ≤ 1 / Real.sin (Real.pi * lam) := by
        gcongr

private lemma sum_Ico_telescope_mul (w E : ℕ → ℂ) (a k : ℕ) :
    (∑ n ∈ Finset.Ico a (a + 1 + k), w n * (E (n + 1) - E n)) =
      w (a + k) * E (a + 1 + k) - w a * E a -
        ∑ n ∈ Finset.Ico a (a + k), (w (n + 1) - w n) * E (n + 1) := by
  induction k with
  | zero => simp [mul_sub]
  | succ k ih =>
    have h1 : a ≤ a + 1 + k := by omega
    have h2 : a ≤ a + k := by omega
    rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by omega, Finset.sum_Ico_succ_top h1, ih,
      show a + (k + 1) = (a + k) + 1 by omega, Finset.sum_Ico_succ_top h2]
    ring_nf

private lemma sum_Ico_abs_sub_of_step_nonneg {u : ℕ → ℝ} {a k : ℕ}
    (h : ∀ n, a ≤ n → n < a + k → u n ≤ u (n + 1)) :
    (∑ n ∈ Finset.Ico a (a + k), |u (n + 1) - u n|) = u (a + k) - u a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : a ≤ a + k := by omega
    rw [show a + (k + 1) = (a + k) + 1 by omega, Finset.sum_Ico_succ_top h1,
      ih (fun n hn1 hn2 => h n hn1 (by omega)),
      abs_of_nonneg (sub_nonneg.mpr (h (a + k) h1 (by omega)))]
    ring

private lemma sum_Ico_abs_sub_of_step_nonpos {u : ℕ → ℝ} {a k : ℕ}
    (h : ∀ n, a ≤ n → n < a + k → u (n + 1) ≤ u n) :
    (∑ n ∈ Finset.Ico a (a + k), |u (n + 1) - u n|) = u a - u (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : a ≤ a + k := by omega
    rw [show a + (k + 1) = (a + k) + 1 by omega, Finset.sum_Ico_succ_top h1,
      ih (fun n hn1 hn2 => h n hn1 (by omega)),
      abs_of_nonpos (sub_nonpos.mpr (h (a + k) h1 (by omega)))]
    ring

/-- Core Kusmin–Landau inequality valid whenever `cotPi (g (n + 1) - g n)` is either step-monotone
or step-antitone across `Ico a b`. -/
private lemma norm_sum_expPhase_le_aux (g : ℕ → ℝ) (a b : ℕ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hbound : ∀ n, a ≤ n → n + 1 < b →
      lam ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ 1 - lam)
    (hcot : (∀ n, a ≤ n → n + 3 ≤ b → cotPi (g (n + 1) - g n) ≤ cotPi (g (n + 2) - g (n + 1))) ∨
            (∀ n, a ≤ n → n + 3 ≤ b → cotPi (g (n + 2) - g (n + 1)) ≤ cotPi (g (n + 1) - g n))) :
    ‖∑ n ∈ Finset.Ico a b, expPhase (g n)‖ ≤ 2 / Real.sin (Real.pi * lam) := by
  have hsin_pos : 0 < Real.sin (Real.pi * lam) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hlam0) (by nlinarith [Real.pi_pos])
  have hsin_le_one : Real.sin (Real.pi * lam) ≤ 1 := Real.sin_le_one _
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
  by_cases hab1 : b = a + 1
  · subst hab1
    rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add, norm_expPhase]
    rw [le_div_iff₀ hsin_pos]
    linarith
  have hk_ex : ∃ k : ℕ, b = a + 2 + k := ⟨b - (a + 2), by omega⟩
  rcases hk_ex with ⟨k, rfl⟩
  let Δ : ℕ → ℝ := fun n => g (n + 1) - g n
  let E : ℕ → ℂ := fun n => expPhase (g n)
  let w : ℕ → ℂ := fun n => klWeight (Δ n)
  have hΔ_mem : ∀ n, a ≤ n → n ≤ a + k → lam ≤ Δ n ∧ Δ n ≤ 1 - lam := by
    intro n hn1 hn2
    exact hbound n hn1 (by omega)
  have hΔ_Ioo : ∀ n, a ≤ n → n ≤ a + k → 0 < Δ n ∧ Δ n < 1 := by
    intro n hn1 hn2
    obtain ⟨h1, h2⟩ := hΔ_mem n hn1 hn2
    exact ⟨lt_of_lt_of_le hlam0 h1, lt_of_le_of_lt h2 (by linarith)⟩
  have hterm : ∀ n ∈ Finset.Ico a (a + 1 + k), E n = w n * (E (n + 1) - E n) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    obtain ⟨hd0, hd1⟩ := hΔ_Ioo n hn1 (by omega)
    have hE_diff : E (n + 1) - E n = E n * (expPhase (Δ n) - 1) := by
      dsimp [E, Δ]
      rw [mul_sub, mul_one, ← expPhase_add, add_sub_cancel]
    rw [hE_diff, ← mul_assoc, mul_comm (w n) (E n), mul_assoc,
      klWeight_mul_expPhase_sub_one hd0 hd1, mul_one]
  have hsplit : (∑ n ∈ Finset.Ico a (a + 2 + k), E n) =
      (w (a + k) + 1) * E (a + 1 + k) - w a * E a -
        ∑ n ∈ Finset.Ico a (a + k), (w (n + 1) - w n) * E (n + 1) := by
    rw [show a + 2 + k = (a + 1 + k) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + 1 + k),
      Finset.sum_congr rfl hterm, sum_Ico_telescope_mul]
    ring
  rw [hsplit]
  have htri : ‖(w (a + k) + 1) * E (a + 1 + k) - w a * E a -
      ∑ n ∈ Finset.Ico a (a + k), (w (n + 1) - w n) * E (n + 1)‖ ≤
      ‖w (a + k) + 1‖ + ‖w a‖ +
        ∑ n ∈ Finset.Ico a (a + k), ‖w (n + 1) - w n‖ := by
    calc ‖(w (a + k) + 1) * E (a + 1 + k) - w a * E a -
          ∑ n ∈ Finset.Ico a (a + k), (w (n + 1) - w n) * E (n + 1)‖
        ≤ ‖(w (a + k) + 1) * E (a + 1 + k) - w a * E a‖ +
            ‖∑ n ∈ Finset.Ico a (a + k), (w (n + 1) - w n) * E (n + 1)‖ := norm_sub_le _ _
      _ ≤ (‖(w (a + k) + 1) * E (a + 1 + k)‖ + ‖w a * E a‖) +
            ∑ n ∈ Finset.Ico a (a + k), ‖(w (n + 1) - w n) * E (n + 1)‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = ‖w (a + k) + 1‖ + ‖w a‖ +
            ∑ n ∈ Finset.Ico a (a + k), ‖w (n + 1) - w n‖ := by
          simp [E]
  have hw_end : ‖w (a + k) + 1‖ ≤ 1 / (2 * Real.sin (Real.pi * lam)) := by
    obtain ⟨hd0, hd1⟩ := hΔ_Ioo (a + k) (by omega) le_rfl
    obtain ⟨hm0, hm1⟩ := hΔ_mem (a + k) (by omega) le_rfl
    rw [norm_klWeight_add_one hd0 hd1]
    gcongr
    exact sin_pi_ge_of_mem hlam0 hlam1 hm0 hm1
  have hw_start : ‖w a‖ ≤ 1 / (2 * Real.sin (Real.pi * lam)) := by
    obtain ⟨hd0, hd1⟩ := hΔ_Ioo a le_rfl (by omega)
    obtain ⟨hm0, hm1⟩ := hΔ_mem a le_rfl (by omega)
    rw [norm_klWeight hd0 hd1]
    gcongr
    exact sin_pi_ge_of_mem hlam0 hlam1 hm0 hm1
  have hsum_w : (∑ n ∈ Finset.Ico a (a + k), ‖w (n + 1) - w n‖) ≤
      1 / Real.sin (Real.pi * lam) := by
    have hnorm_eq : (∑ n ∈ Finset.Ico a (a + k), ‖w (n + 1) - w n‖) =
        (∑ n ∈ Finset.Ico a (a + k), |cotPi (Δ (n + 1)) - cotPi (Δ n)|) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => norm_klWeight_sub _ _
    have htele : (∑ n ∈ Finset.Ico a (a + k), |cotPi (Δ (n + 1)) - cotPi (Δ n)|) ≤
        |cotPi (Δ (a + k))| + |cotPi (Δ a)| := by
      rcases hcot with hinc | hdec
      · have hstep := sum_Ico_abs_sub_of_step_nonneg (u := fun n => cotPi (Δ n)) (a := a) (k := k)
          (fun n hn1 hn2 => hinc n hn1 (by omega))
        rw [hstep]
        linarith [le_abs_self (cotPi (Δ (a + k))), neg_le_abs (cotPi (Δ a))]
      · have hstep := sum_Ico_abs_sub_of_step_nonpos (u := fun n => cotPi (Δ n)) (a := a) (k := k)
          (fun n hn1 hn2 => hdec n hn1 (by omega))
        rw [hstep]
        linarith [le_abs_self (cotPi (Δ a)), neg_le_abs (cotPi (Δ (a + k)))]
    have hc1 : |cotPi (Δ (a + k))| ≤ 1 / Real.sin (Real.pi * lam) := by
      obtain ⟨hm0, hm1⟩ := hΔ_mem (a + k) (by omega) le_rfl
      exact abs_cotPi_le_of_mem hlam0 hlam1 hm0 hm1
    have hc2 : |cotPi (Δ a)| ≤ 1 / Real.sin (Real.pi * lam) := by
      obtain ⟨hm0, hm1⟩ := hΔ_mem a le_rfl (by omega)
      exact abs_cotPi_le_of_mem hlam0 hlam1 hm0 hm1
    rw [hnorm_eq]
    linarith
  have hcomb : 1 / (2 * Real.sin (Real.pi * lam)) + 1 / (2 * Real.sin (Real.pi * lam)) +
      1 / Real.sin (Real.pi * lam) = 2 / Real.sin (Real.pi * lam) := by ring
  linarith

/-- **Kusmin–Landau Monotone-Phase Inequality (`norm_sum_exp_le_of_monotone_diff`):**
If `Δ(n) = g(n + 1) - g(n)` is monotone non-decreasing on `[a, b - 1)` and satisfies
`0 < lam ≤ Δ(n) ≤ 1 - lam` (`lam ≤ 1 / 2`), then
`‖∑ n ∈ Finset.Ico a b, exp(2π i g(n))‖ ≤ 2 / sin(π lam)`. -/
theorem norm_sum_exp_le_of_monotone_diff (g : ℕ → ℝ) (a b : ℕ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hmono : ∀ n, a ≤ n → n + 3 ≤ b → g (n + 1) - g n ≤ g (n + 2) - g (n + 1))
    (hbound : ∀ n, a ≤ n → n + 1 < b →
      lam ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ 1 - lam) :
    ‖∑ n ∈ Finset.Ico a b, Complex.exp (2 * ↑Real.pi * Complex.I * ↑(g n))‖ ≤
      2 / Real.sin (Real.pi * lam) := by
  refine norm_sum_expPhase_le_aux g a b hlam0 hlam1 hbound (Or.inr fun n hn1 hn2 => ?_)
  obtain ⟨h1a, h1b⟩ := hbound n hn1 (by omega)
  obtain ⟨h2a, h2b⟩ := hbound (n + 1) (by omega) (by omega)
  exact antitoneOn_cotPi ⟨lt_of_lt_of_le hlam0 h1a, lt_of_le_of_lt h1b (by linarith)⟩
    ⟨lt_of_lt_of_le hlam0 h2a, lt_of_le_of_lt h2b (by linarith)⟩ (hmono n hn1 hn2)

/-- **Kusmin–Landau Antitone-Phase Inequality (`norm_sum_exp_le_of_antitone_diff`):**
If `Δ(n) = g(n + 1) - g(n)` is monotone non-increasing (antitone) on `[a, b - 1)` and satisfies
`0 < lam ≤ Δ(n) ≤ 1 - lam` (`lam ≤ 1 / 2`), then
`‖∑ n ∈ Finset.Ico a b, exp(2π i g(n))‖ ≤ 2 / sin(π lam)`. -/
theorem norm_sum_exp_le_of_antitone_diff (g : ℕ → ℝ) (a b : ℕ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hanti : ∀ n, a ≤ n → n + 3 ≤ b → g (n + 2) - g (n + 1) ≤ g (n + 1) - g n)
    (hbound : ∀ n, a ≤ n → n + 1 < b →
      lam ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ 1 - lam) :
    ‖∑ n ∈ Finset.Ico a b, Complex.exp (2 * ↑Real.pi * Complex.I * ↑(g n))‖ ≤
      2 / Real.sin (Real.pi * lam) := by
  refine norm_sum_expPhase_le_aux g a b hlam0 hlam1 hbound (Or.inl fun n hn1 hn2 => ?_)
  obtain ⟨h1a, h1b⟩ := hbound n hn1 (by omega)
  obtain ⟨h2a, h2b⟩ := hbound (n + 1) (by omega) (by omega)
  exact antitoneOn_cotPi ⟨lt_of_lt_of_le hlam0 h2a, lt_of_le_of_lt h2b (by linarith)⟩
    ⟨lt_of_lt_of_le hlam0 h1a, lt_of_le_of_lt h1b (by linarith)⟩ (hanti n hn1 hn2)

/-- Jordan-bound corollary `2 / sin(π lam) ≤ 1 / lam` for `0 < lam ≤ 1 / 2`. -/
theorem two_div_sin_pi_mul_le_one_div {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    2 / Real.sin (Real.pi * lam) ≤ 1 / lam := by
  have hsin_ge : 2 * lam ≤ Real.sin (Real.pi * lam) := by
    have h := Real.mul_le_sin (x := Real.pi * lam)
      (by positivity) (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * lam) = 2 * lam := by
      field_simp [Real.pi_pos.ne']
    rwa [h2] at h
  have h2lam : 0 < 2 * lam := by positivity
  calc 2 / Real.sin (Real.pi * lam)
      ≤ 2 / (2 * lam) := by gcongr
    _ = 1 / lam := by field_simp [hlam0.ne']

/-- **Monotone-Weight Abel Partial Summation Bound:**
If `w : ℕ → ℝ` is non-negative and non-increasing on `[a, b)`, and every prefix partial sum
`∑ n ∈ Ico a m, z n` (`a < m ≤ b`) has norm at most `B ≥ 0`, then
`‖∑ n ∈ Finset.Ico a b, (w n : ℂ) * z n‖ ≤ w a * B`. -/
theorem norm_sum_mul_le_of_antitone (w : ℕ → ℝ) (z : ℕ → ℂ) (a b : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hw_nonneg : ∀ n, a ≤ n → 0 ≤ w n)
    (hw_anti : ∀ n, a ≤ n → n + 1 < b → w (n + 1) ≤ w n)
    (hS : ∀ m, a < m → m ≤ b → ‖∑ n ∈ Finset.Ico a m, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ico a b, (w n : ℂ) * z n‖ ≤ w a * B := by
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
    exact mul_nonneg (hw_nonneg a le_rfl) hB
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + 1 + k := ⟨b - (a + 1), by omega⟩
  let S : ℕ → ℂ := fun j => ∑ n ∈ Finset.Ico a (a + j), z n
  have habel : ∀ m : ℕ,
      (∑ n ∈ Finset.Ico a (a + 1 + m), (w n : ℂ) * z n) =
        (w (a + m) : ℂ) * S (m + 1) +
          ∑ j ∈ Finset.range m, ((w (a + j) - w (a + j + 1) : ℝ) : ℂ) * S (j + 1) := by
    intro m
    induction m with
    | zero =>
      simp [S]
    | succ m ih =>
      have h1 : a ≤ a + 1 + m := by omega
      have hS_step : z (a + 1 + m) = S (m + 2) - S (m + 1) := by
        dsimp [S]
        rw [show a + (m + 2) = (a + 1 + m) + 1 by omega, Finset.sum_Ico_succ_top h1]
        ring_nf
      rw [show a + 1 + (m + 1) = (a + 1 + m) + 1 by omega, Finset.sum_Ico_succ_top h1,
        ih, Finset.sum_range_succ, hS_step]
      push_cast
      ring_nf
  have htele_w : ∀ m : ℕ,
      w (a + m) + (∑ j ∈ Finset.range m, (w (a + j) - w (a + j + 1))) = w a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring_nf
  rw [habel k]
  calc ‖(w (a + k) : ℂ) * S (k + 1) +
        ∑ j ∈ Finset.range k, ((w (a + j) - w (a + j + 1) : ℝ) : ℂ) * S (j + 1)‖
      ≤ ‖(w (a + k) : ℂ) * S (k + 1)‖ +
          ‖∑ j ∈ Finset.range k, ((w (a + j) - w (a + j + 1) : ℝ) : ℂ) * S (j + 1)‖ :=
        norm_add_le _ _
    _ ≤ w (a + k) * ‖S (k + 1)‖ +
          ∑ j ∈ Finset.range k, (w (a + j) - w (a + j + 1)) * ‖S (j + 1)‖ := by
        gcongr
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hw_nonneg (a + k) (by omega))]
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          have hj_lt : j < k := Finset.mem_range.mp hj
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hw_anti (a + j) (by omega) (by omega)))]
    _ ≤ w (a + k) * B +
          ∑ j ∈ Finset.range k, (w (a + j) - w (a + j + 1)) * B := by
        gcongr with j hj
        · exact hw_nonneg (a + k) (by omega)
        · exact hS (a + (k + 1)) (by omega) (by omega)
        · have hj_lt : j < k := Finset.mem_range.mp hj
          exact sub_nonneg.mpr (hw_anti (a + j) (by omega) (by omega))
        · have hj_lt : j < k := Finset.mem_range.mp hj
          exact hS (a + (j + 1)) (by omega) (by omega)
    _ = (w (a + k) + ∑ j ∈ Finset.range k, (w (a + j) - w (a + j + 1))) * B := by
        rw [← Finset.sum_mul, add_mul]
    _ = w a * B := by rw [htele_w k]

/-- Relation between `(n : ℂ) ^ (-s)` (`1 ≤ n`) and `((n : ℝ) ^ (-s.re)) * expPhase (...)`. -/
theorem natCast_cpow_neg_eq {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (n : ℂ) ^ (-s) =
      (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * expPhase (-(s.im / (2 * Real.pi)) * Real.log n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    ← Complex.ofReal_log hn_pos.le, Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp,
    expPhase, ← Complex.exp_add]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  conv_lhs => rw [← Complex.re_add_im s]
  push_cast
  field_simp [hpi]
  ring

/-- Equality of norms between `∑ n ∈ S, expPhase (-(τ/(2π)) f n)` and `∑ n ∈ S, expPhase ((|τ|/(2π)) f n)`. -/
theorem norm_sum_expPhase_neg_im_eq (S : Finset ℕ) (τ : ℝ) (f : ℕ → ℝ) :
    ‖∑ n ∈ S, expPhase (-(τ / (2 * Real.pi)) * f n)‖ =
      ‖∑ n ∈ S, expPhase ((|τ| / (2 * Real.pi)) * f n)‖ := by
  rcases le_total 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
    have hconj : (∑ n ∈ S, expPhase (-(τ / (2 * Real.pi)) * f n)) =
        conj (∑ n ∈ S, expPhase ((τ / (2 * Real.pi)) * f n)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [conj_expPhase]
      congr 1
      ring
    rw [hconj, Complex.norm_conj]
  · rw [abs_of_nonpos hτ]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    ring

/-- Monotone-weight Abel summation specialized to Dirichlet polynomials `∑ n ∈ Ico a b, (n : ℂ) ^ (-s)`. -/
theorem norm_sum_cpow_neg_le_of_expPhase_le {a b : ℕ} (ha : 1 ≤ a) {s : ℂ} (hσ : 0 ≤ s.re)
    {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ m, a < m → m ≤ b →
      ‖∑ n ∈ Finset.Ico a m, expPhase ((|s.im| / (2 * Real.pi)) * Real.log n)‖ ≤ B) :
    ‖∑ n ∈ Finset.Ico a b, (n : ℂ) ^ (-s)‖ ≤ (a : ℝ) ^ (-s.re) * B := by
  have hrew : (∑ n ∈ Finset.Ico a b, (n : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Ico a b,
        (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * expPhase (-(s.im / (2 * Real.pi)) * Real.log n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    exact natCast_cpow_neg_eq (le_trans ha (Finset.mem_Ico.mp hn).1) s
  rw [hrew]
  refine norm_sum_mul_le_of_antitone (fun n => (n : ℝ) ^ (-s.re))
    (fun n => expPhase (-(s.im / (2 * Real.pi)) * Real.log n)) a b hB
    (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (fun n hn _ => ?_)
    (fun m hm1 hm2 => ?_)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_succ n) (by linarith)
  · rw [norm_sum_expPhase_neg_im_eq]
    exact hS m hm1 hm2

private lemma log_add_one_sub_log_bounds {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧ Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hx1 : 0 < x + 1 := by linarith
  have hcont : ContinuousOn Real.log (Icc x (x + 1)) := by
    intro y hy
    exact (Real.continuousAt_log (lt_of_lt_of_le hx hy.1).ne').continuousWithinAt
  have hderiv : ∀ y ∈ Ioo x (x + 1), HasDerivAt Real.log y⁻¹ y := by
    intro y hy
    exact Real.hasDerivAt_log (lt_trans hx hy.1).ne'
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope Real.log (fun y => y⁻¹) (by linarith) hcont hderiv
  have hdiff : Real.log (x + 1) - Real.log x = 1 / ξ := by
    have : (x + 1) - x = 1 := by ring
    rw [this, div_one] at hEq
    rw [← hEq, one_div]
  rw [hdiff]
  have hξ_pos : 0 < ξ := lt_trans hx hξ.1
  exact ⟨one_div_le_one_div_of_le hξ_pos hξ.2.le, one_div_le_one_div_of_le hx hξ.1.le⟩

private lemma log_diff_antitone_nat {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) ≤
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
  have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 2 by omega)
  rw [← Real.log_div hn2.ne' hn1.ne', ← Real.log_div hn1.ne' hn0.ne']
  refine Real.log_le_log (div_pos hn2 hn1) ?_
  rw [div_le_div_iff₀ hn1 hn0]
  push_cast
  nlinarith

private lemma norm_sum_expPhase_log_tail_le {T : ℝ} (hT : 1 ≤ T) {a m : ℕ}
    (ha : (T / 3) < (a : ℝ)) (ham : a < m) :
    ‖∑ n ∈ Finset.Ico a m, expPhase ((T / (2 * Real.pi)) * Real.log n)‖ ≤
      (2 * Real.pi / T) * (m : ℝ) := by
  have ha1 : 1 ≤ a := by
    by_contra h
    have ha0 : a = 0 := by omega
    subst ha0
    simp at ha
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let lam : ℝ := T / (2 * Real.pi * (m : ℝ))
  have hlam0 : 0 < lam := by
    dsimp [lam]
    positivity
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hupper_a : T / (2 * Real.pi * (a : ℝ)) < 1 / 2 := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := lt_trans (by positivity) ha
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlam_le_a : lam ≤ T / (2 * Real.pi * (a : ℝ)) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hle : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham.le
    dsimp [lam]
    gcongr
  have hlam1 : lam ≤ 1 / 2 := le_of_lt (lt_of_le_of_lt hlam_le_a hupper_a)
  let g : ℕ → ℝ := fun n => (T / (2 * Real.pi)) * Real.log n
  have hanti : ∀ n, a ≤ n → n + 3 ≤ m → g (n + 2) - g (n + 1) ≤ g (n + 1) - g n := by
    intro n hn1 _
    dsimp [g]
    rw [← mul_sub, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact log_diff_antitone_nat (le_trans ha1 hn1)
  have hbound : ∀ n, a ≤ n → n + 1 < m → lam ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ 1 - lam := by
    intro n hn1 hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    obtain ⟨hL, hU⟩ := log_add_one_sub_log_bounds hn_pos
    have hgd : g (n + 1) - g n = (T / (2 * Real.pi)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
      dsimp [g]
      rw [hcast1]
      ring
    rw [hgd]
    constructor
    · have hn1_le_m : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hn2.le
      calc lam
          = (T / (2 * Real.pi)) * (1 / (m : ℝ)) := by dsimp [lam]; ring
        _ ≤ (T / (2 * Real.pi)) * (1 / ((n : ℝ) + 1)) := by
            gcongr
        _ ≤ (T / (2 * Real.pi)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
            gcongr
    · have ha_le_n : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      calc (T / (2 * Real.pi)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
          ≤ (T / (2 * Real.pi)) * (1 / (n : ℝ)) := by gcongr
        _ ≤ (T / (2 * Real.pi)) * (1 / (a : ℝ)) := by gcongr
        _ = T / (2 * Real.pi * (a : ℝ)) := by ring
        _ ≤ 1 / 2 := le_of_lt hupper_a
        _ ≤ 1 - lam := by linarith
  have hkl := norm_sum_exp_le_of_antitone_diff g a m hlam0 hlam1 hanti hbound
  have hjord := two_div_sin_pi_mul_le_one_div hlam0 hlam1
  have hinv : 1 / lam = (2 * Real.pi / T) * (m : ℝ) := by
    dsimp [lam]
    field_simp [hT.trans_lt' zero_lt_one |>.ne', Real.pi_pos.ne', hm_pos.ne']
  simpa [expPhase, g, hinv] using hkl.trans hjord

private lemma norm_sum_mul_le_of_antitone_linear (w : ℕ → ℝ) (z : ℕ → ℂ) (a b : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hw_nonneg : ∀ n, a ≤ n → 0 ≤ w n)
    (hw_anti : ∀ n, a ≤ n → n + 1 < b → w (n + 1) ≤ w n)
    (hS : ∀ m, a < m → m ≤ b → ‖∑ n ∈ Finset.Ico a m, z n‖ ≤ C * (m : ℝ)) :
    ‖∑ n ∈ Finset.Ico a b, (w n : ℂ) * z n‖ ≤
      C * ((a : ℝ) * w a + ∑ n ∈ Finset.Ico a b, w n) := by
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty, norm_zero, add_zero]
    exact mul_nonneg hC (mul_nonneg (Nat.cast_nonneg a) (hw_nonneg a le_rfl))
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + 1 + k := ⟨b - (a + 1), by omega⟩
  let S : ℕ → ℂ := fun j => ∑ n ∈ Finset.Ico a (a + j), z n
  have habel : ∀ m : ℕ,
      (∑ n ∈ Finset.Ico a (a + 1 + m), (w n : ℂ) * z n) =
        (w (a + m) : ℂ) * S (m + 1) +
          ∑ j ∈ Finset.range m, ((w (a + j) - w (a + j + 1) : ℝ) : ℂ) * S (j + 1) := by
    intro m
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have h1 : a ≤ a + 1 + m := by omega
      have hS_step : z (a + 1 + m) = S (m + 2) - S (m + 1) := by
        dsimp [S]
        rw [show a + (m + 2) = (a + 1 + m) + 1 by omega, Finset.sum_Ico_succ_top h1]
        ring_nf
      rw [show a + 1 + (m + 1) = (a + 1 + m) + 1 by omega, Finset.sum_Ico_succ_top h1,
        ih, Finset.sum_range_succ, hS_step]
      push_cast
      ring_nf
  have htele_lin : ∀ m : ℕ,
      w (a + m) * ((a + (m + 1) : ℕ) : ℝ) +
        (∑ j ∈ Finset.range m, (w (a + j) - w (a + j + 1)) * ((a + (j + 1) : ℕ) : ℝ)) =
      (a : ℝ) * w a + ∑ n ∈ Finset.Ico a (a + 1 + m), w n := by
    intro m
    induction m with
    | zero =>
      rw [Finset.sum_range_zero, add_zero, show a + 1 + 0 = a + 1 by omega,
        Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
      push_cast
      ring_nf
    | succ m ih =>
      have h1 : a ≤ a + 1 + m := by omega
      rw [Finset.sum_range_succ,
        show a + 1 + (m + 1) = (a + 1 + m) + 1 by omega,
        Finset.sum_Ico_succ_top h1]
      have hsum_ih : (∑ k ∈ Finset.Ico a (a + 1 + m), w k) =
          w (a + m) * ((a + (m + 1) : ℕ) : ℝ) +
            (∑ j ∈ Finset.range m, (w (a + j) - w (a + j + 1)) * ((a + (j + 1) : ℕ) : ℝ)) -
            (a : ℝ) * w a := by
        linarith [ih]
      rw [hsum_ih]
      have h2 : a + m + 1 = a + (m + 1) := by omega
      have h3 : a + 1 + m = a + (m + 1) := by omega
      rw [h2, h3]
      push_cast
      ring
  rw [habel k]
  calc ‖(w (a + k) : ℂ) * S (k + 1) +
        ∑ j ∈ Finset.range k, ((w (a + j) - w (a + j + 1) : ℝ) : ℂ) * S (j + 1)‖
      ≤ ‖(w (a + k) : ℂ) * S (k + 1)‖ +
          ‖∑ j ∈ Finset.range k, ((w (a + j) - w (a + j + 1) : ℝ) : ℂ) * S (j + 1)‖ :=
        norm_add_le _ _
    _ ≤ w (a + k) * ‖S (k + 1)‖ +
          ∑ j ∈ Finset.range k, (w (a + j) - w (a + j + 1)) * ‖S (j + 1)‖ := by
        gcongr
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hw_nonneg (a + k) (by omega))]
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          have hj_lt : j < k := Finset.mem_range.mp hj
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hw_anti (a + j) (by omega) (by omega)))]
    _ ≤ w (a + k) * (C * ((a + (k + 1) : ℕ) : ℝ)) +
          ∑ j ∈ Finset.range k, (w (a + j) - w (a + j + 1)) * (C * ((a + (j + 1) : ℕ) : ℝ)) := by
        gcongr with j hj
        · exact hw_nonneg (a + k) (by omega)
        · exact hS (a + (k + 1)) (by omega) (by omega)
        · have hj_lt : j < k := Finset.mem_range.mp hj
          exact sub_nonneg.mpr (hw_anti (a + j) (by omega) (by omega))
        · have hj_lt : j < k := Finset.mem_range.mp hj
          exact hS (a + (j + 1)) (by omega) (by omega)
    _ = C * (w (a + k) * ((a + (k + 1) : ℕ) : ℝ) +
          ∑ j ∈ Finset.range k, (w (a + j) - w (a + j + 1)) * ((a + (j + 1) : ℕ) : ℝ)) := by
        have hpull : (∑ j ∈ Finset.range k, (w (a + j) - w (a + j + 1)) * (C * ((a + (j + 1) : ℕ) : ℝ))) =
            C * ∑ j ∈ Finset.range k, (w (a + j) - w (a + j + 1)) * ((a + (j + 1) : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpull]
        ring
    _ = C * ((a : ℝ) * w a + ∑ n ∈ Finset.Ico a (a + 1 + k), w n) := by rw [htele_lin k]

private lemma rpow_neg_three_quarters_step (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * ((n : ℝ) ^ (1 / 4 : ℝ) - ((n - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
  by_cases hn1 : n = 1
  · subst hn1
    norm_num
  have hn2 : 2 ≤ n := by omega
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have : (n - 1) + 1 = n := by omega
    exact_mod_cast this
  have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by linarith
  let f : ℝ → ℝ := fun x => 4 * x ^ (1 / 4 : ℝ)
  have hcont : ContinuousOn f (Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
    refine ContinuousOn.const_mul ?_ 4
    exact (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).continuousOn
  have hderiv : ∀ x ∈ Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
      HasDerivAt f (x ^ (-(3 / 4 : ℝ))) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hnm1_pos hx.1
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := (1 / 4 : ℝ)) (Or.inl hx_pos.ne')).const_mul 4
    convert hd using 1
    ring_nf
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f (fun x => x ^ (-(3 / 4 : ℝ))) hlt hcont hderiv
  have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by linarith
  rw [hsub1, div_one] at hEq
  have hξ_pos : 0 < ξ := lt_trans hnm1_pos hξ.1
  have hle : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ ξ ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by norm_num)
  dsimp [f] at hEq
  linarith

private lemma sum_Icc_rpow_neg_three_quarters_le (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
    have hstep := rpow_neg_three_quarters_step (M + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    linarith

/-- **Hardy–Littlewood Approximate Functional Equation on `3 / 4 ≤ s.re ≤ 2` (`16 ≤ |s.im|`):**
Truncating the Dirichlet series of `riemannZeta s` at `⌊|s.im| / 3⌋₊` incurs a uniform `O(1)`
error (`≤ 30`) across the entire vertical strip `3 / 4 ≤ s.re ≤ 2`, `16 ≤ |s.im|`. -/
theorem norm_riemannZeta_sub_sum_div_three_le {s : ℂ}
    (hσ_lo : 3 / 4 ≤ s.re) (hσ_hi : s.re ≤ 2) (ht : 16 ≤ |s.im|) :
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 ⌊|s.im| / 3⌋₊, (n : ℂ) ^ (-s)‖ ≤ 30 := by
  set T : ℝ := |s.im|
  have hT_pos : 0 < T := by linarith
  have hs_pos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    have hT0 : T = 0 := by simp [T, h]
    linarith
  let N₀ : ℕ := ⌊T / 3⌋₊
  let M : ℕ := ⌊T ^ 2⌋₊ + 1
  have hN₀_ge : 5 ≤ N₀ := by
    dsimp [N₀]
    exact Nat.le_floor (by norm_num; linarith)
  have hT2_lt_M : T ^ 2 < (M : ℝ) := by
    dsimp [M]
    push_cast
    exact Nat.lt_floor_add_one (T ^ 2)
  have hM_le_2T2 : (M : ℝ) ≤ 2 * T ^ 2 := by
    dsimp [M]
    push_cast
    have hfl : (⌊T ^ 2⌋₊ : ℝ) ≤ T ^ 2 := Nat.floor_le (by positivity)
    nlinarith
  have hN₀_le_M : N₀ ≤ M := by
    have : (N₀ : ℝ) < (M : ℝ) := by
      have h1 : (N₀ : ℝ) ≤ T / 3 := Nat.floor_le (by positivity)
      nlinarith
    exact_mod_cast this.le
  have hM1 : 1 ≤ M := by omega
  -- 1. Euler-Maclaurin error at M = ⌊T^2⌋₊ + 1 is ≤ 5
  have hEM : ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)‖ ≤ 5 := by
    have hbase := norm_riemannZeta_sub_sum_le hM1 hs_pos hs1
    have hs_sub_one : T ≤ ‖s - 1‖ := by
      have him : |(s - 1).im| = T := by simp [T]
      rw [← him]
      exact Complex.abs_im_le_norm (s - 1)
    have hnorm_s : ‖s‖ ≤ 2 * T := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 2 + T := by
            have : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, hσ_hi⟩
            linarith
        _ ≤ 2 * T := by linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hpole : (M : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ 2 := by
      have hM_exp : (M : ℝ) ^ (1 - s.re) ≤ (M : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM_ge_one (by linarith)
      calc (M : ℝ) ^ (1 - s.re) / ‖s - 1‖
          ≤ (M : ℝ) ^ (1 / 4 : ℝ) / T :=
            div_le_div₀ (by positivity) hM_exp hT_pos hs_sub_one
        _ ≤ (2 * T ^ 2) ^ (1 / 4 : ℝ) / T := by gcongr
        _ ≤ (16 * T ^ 2) ^ (1 / 4 : ℝ) / T := by gcongr; norm_num
        _ = 2 * T ^ (1 / 2 : ℝ) / T := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num),
              show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
              ← Real.rpow_natCast T 2, ← Real.rpow_mul hT_pos.le]
            norm_num
        _ ≤ 2 * T / T := by
            gcongr
            calc T ^ (1 / 2 : ℝ) ≤ T ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = T := Real.rpow_one T
        _ = 2 := by field_simp [hT_pos.ne']
    have htail : ‖s‖ * (M : ℝ) ^ (-s.re) / s.re ≤ 3 := by
      have hM_neg : (M : ℝ) ^ (-s.re) ≤ (T ^ 2) ^ (-(3 / 4 : ℝ)) := by
        calc (M : ℝ) ^ (-s.re)
            ≤ (M : ℝ) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hM_ge_one (by linarith)
          _ ≤ (T ^ 2) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hT2_lt_M.le (by norm_num)
      have hT32 : (T ^ 2) ^ (-(3 / 4 : ℝ)) ≤ 1 / T := by
        rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT_pos.le,
          show ((2 : ℕ) : ℝ) * -(3 / 4 : ℝ) = -(3 / 2 : ℝ) by norm_num]
        calc T ^ (-(3 / 2 : ℝ))
            ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = 1 / T := by rw [Real.rpow_neg_one, one_div]
      calc ‖s‖ * (M : ℝ) ^ (-s.re) / s.re
          ≤ (2 * T) * (1 / T) / (3 / 4 : ℝ) := by
            gcongr
            · exact le_trans hM_neg hT32
        _ = 8 / 3 := by field_simp [hT_pos.ne']; ring
        _ ≤ 3 := by norm_num
    linarith
  -- 2. Kusmin-Landau + Abel summation on Ico (N₀ + 1) (M + 1) is ≤ 25
  have hsplit_sum : (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) -
      (∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Ico (N₀ + 1) (M + 1), (n : ℂ) ^ (-s) := by
    have hdisj : Disjoint (Finset.Icc 1 N₀) (Finset.Ico (N₀ + 1) (M + 1)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have := (Finset.mem_Icc.mp hn1).2
      have := (Finset.mem_Ico.mp hn2).1
      omega
    have hunion : Finset.Icc 1 N₀ ∪ Finset.Ico (N₀ + 1) (M + 1) = Finset.Icc 1 M := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [← hunion, Finset.sum_union hdisj]
    ring
  have hKL_bridge : ‖∑ n ∈ Finset.Ico (N₀ + 1) (M + 1), (n : ℂ) ^ (-s)‖ ≤ 25 := by
    let a : ℕ := N₀ + 1
    let b : ℕ := M + 1
    have ha_gt : T / 3 < (a : ℝ) := by
      dsimp [a, N₀]
      push_cast
      exact Nat.lt_floor_add_one (T / 3)
    have ha_le_T : (a : ℝ) ≤ T := by
      dsimp [a, N₀]
      push_cast
      have : (⌊T / 3⌋₊ : ℝ) ≤ T / 3 := Nat.floor_le (by positivity)
      linarith
    have hrew : (∑ n ∈ Finset.Ico a b, (n : ℂ) ^ (-s)) =
        ∑ n ∈ Finset.Ico a b,
          (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * expPhase (-(s.im / (2 * Real.pi)) * Real.log n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ico.mp hn).1
        omega
      exact natCast_cpow_neg_eq hn1 s
    rw [hrew]
    have hlin := norm_sum_mul_le_of_antitone_linear
      (fun n => (n : ℝ) ^ (-s.re))
      (fun n => expPhase (-(s.im / (2 * Real.pi)) * Real.log n))
      a b (C := 2 * Real.pi / T) (by positivity)
      (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n hn _ => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        exact Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_succ n) (by linarith))
      (fun m hm1 _ => by
        rw [norm_sum_expPhase_neg_im_eq]
        exact norm_sum_expPhase_log_tail_le (by linarith) ha_gt hm1)
    have hw_le_34 : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
      intro n hn
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have ha_term : (a : ℝ) * (a : ℝ) ^ (-s.re) ≤ T ^ (1 / 2 : ℝ) := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      calc (a : ℝ) * (a : ℝ) ^ (-s.re)
          ≤ (a : ℝ) * (a : ℝ) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hw_le_34 a (by omega)) ha_pos.le
        _ = (a : ℝ) ^ (1 : ℝ) * (a : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = (a : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add ha_pos]
            norm_num
        _ ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow ha_pos.le ha_le_T (by norm_num)
        _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsum_term : (∑ n ∈ Finset.Ico a b, (n : ℝ) ^ (-s.re)) ≤ 8 * T ^ (1 / 2 : ℝ) := by
      have hsub_Icc : Finset.Ico a b ⊆ Finset.Icc 1 M := by
        intro n hn
        simp only [Finset.mem_Ico, Finset.mem_Icc, a, b] at hn ⊢
        omega
      calc (∑ n ∈ Finset.Ico a b, (n : ℝ) ^ (-s.re))
          ≤ ∑ n ∈ Finset.Ico a b, (n : ℝ) ^ (-(3 / 4 : ℝ)) :=
            Finset.sum_le_sum fun n hn => hw_le_34 n (by
              have := (Finset.mem_Ico.mp hn).1; omega)
        _ ≤ ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(3 / 4 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ => by positivity
        _ ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := sum_Icc_rpow_neg_three_quarters_le M
        _ ≤ 4 * (16 * T ^ 2) ^ (1 / 4 : ℝ) := by
            gcongr
            linarith
        _ = 8 * T ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num),
              show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
              ← Real.rpow_natCast T 2, ← Real.rpow_mul hT_pos.le]
            ring_nf
    have hpi_le : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hT_sqrt : T ^ (1 / 2 : ℝ) / T ≤ 1 / 4 := by
      have h16 : (4 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
        calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
          _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) ht (by norm_num)
      have hsq : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
        rw [← Real.rpow_add hT_pos]
        norm_num
      rw [div_le_div_iff₀ hT_pos (by norm_num)]
      nlinarith
    calc ‖∑ n ∈ Finset.Ico a b,
            (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * expPhase (-(s.im / (2 * Real.pi)) * Real.log n)‖
        ≤ (2 * Real.pi / T) * ((a : ℝ) * (a : ℝ) ^ (-s.re) + ∑ n ∈ Finset.Ico a b, (n : ℝ) ^ (-s.re)) := hlin
      _ ≤ (8 / T) * (T ^ (1 / 2 : ℝ) + 8 * T ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = 72 * (T ^ (1 / 2 : ℝ) / T) := by ring
      _ ≤ 72 * (1 / 4 : ℝ) := by gcongr
      _ ≤ 25 := by norm_num
  have hdecomp : riemannZeta s - (∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-s)) =
      (riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) +
        ((∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) - ∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-s)) := by
    ring
  rw [hdecomp, hsplit_sum]
  exact (norm_add_le _ _).trans (by linarith)

/-- Crude polynomial upper bound `‖riemannZeta s‖ ≤ |s.im| + 30` on `3 / 4 ≤ s.re ≤ 2`, `16 ≤ |s.im|`. -/
theorem norm_riemannZeta_le_of_three_quarters_le_re {s : ℂ}
    (hσ_lo : 3 / 4 ≤ s.re) (hσ_hi : s.re ≤ 2) (ht : 16 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ |s.im| + 30 := by
  have happrox := norm_riemannZeta_sub_sum_div_three_le hσ_lo hσ_hi ht
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 ⌊|s.im| / 3⌋₊, (n : ℂ) ^ (-s)‖ ≤ |s.im| := by
    calc ‖∑ n ∈ Finset.Icc 1 ⌊|s.im| / 3⌋₊, (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊|s.im| / 3⌋₊, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊|s.im| / 3⌋₊, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
      _ = (⌊|s.im| / 3⌋₊ : ℝ) := by simp
      _ ≤ |s.im| / 3 := Nat.floor_le (by positivity)
      _ ≤ |s.im| := by linarith
  calc ‖riemannZeta s‖
      ≤ ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 ⌊|s.im| / 3⌋₊, (n : ℂ) ^ (-s)‖ +
          ‖∑ n ∈ Finset.Icc 1 ⌊|s.im| / 3⌋₊, (n : ℂ) ^ (-s)‖ := norm_le_norm_sub_add _ _
    _ ≤ 30 + |s.im| := add_le_add happrox hsum_le
    _ = |s.im| + 30 := add_comm _ _

/-!
## 3. Inductive `k`-Fold Weyl–Van der Corput Engine & Near-`1` Sub-Convexity of `riemannZeta`
-/

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ S, x i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (x i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : (∑ i ∈ S, ∑ j ∈ S, (x i - x j) ^ 2) =
      2 * ((S.card : ℝ) * ∑ i ∈ S, (x i) ^ 2 - (∑ i ∈ S, x i) ^ 2) := by
    have h1 : ∀ i ∈ S, (∑ j ∈ S, (x i - x j) ^ 2) =
        (S.card : ℝ) * (x i) ^ 2 - 2 * x i * (∑ j ∈ S, x j) + ∑ j ∈ S, (x j) ^ 2 := by
      intro i _
      have : (∑ j ∈ S, (x i - x j) ^ 2) =
          ∑ j ∈ S, ((x i) ^ 2 - 2 * x i * x j + (x j) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x_1 ∈ S, 2 * x x_1 * ∑ j ∈ S, x j) = 2 * (∑ i ∈ S, x i) ^ 2 := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hmid]
    ring
  linarith

private lemma norm_sum_range_sq_expand (v : ℕ → ℂ) (H : ℕ) :
    ‖∑ h ∈ Finset.range H, v h‖ ^ 2 =
      (∑ h ∈ Finset.range H, ‖v h‖ ^ 2) +
        2 * ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range h₁, (v h₁ * conj (v h₂)).re := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hnorm : ∀ z w : ℂ, ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (w * conj z).re := by
      intro z w
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
      ring
    rw [hnorm (∑ h ∈ Finset.range H, v h) (v H), ih]
    have hre : (v H * conj (∑ h ∈ Finset.range H, v h)).re =
        ∑ h ∈ Finset.range H, (v H * conj (v h)).re := by
      rw [map_sum, Finset.mul_sum, Complex.re_sum]
    rw [hre]
    ring

private lemma sum_range_triangle_swap {α : Type*} [AddCommMonoid α] (Φ : ℕ → ℕ → α) (H : ℕ) :
    (∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range h₁, Φ h₁ h₂) =
      ∑ h₂ ∈ Finset.range H, ∑ h₁ ∈ Finset.Ico (h₂ + 1) H, Φ h₁ h₂ := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [Finset.Ico_eq_empty (by omega : ¬ (H + 1 < H + 1)), Finset.sum_empty, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
    have hh₂_lt : h₂ < H := Finset.mem_range.mp hh₂
    rw [Finset.sum_Ico_succ_top (by omega : h₂ + 1 ≤ H)]

/-- **One-Step Weyl–Cauchy–Schwarz Differencing Inequality (`weyl_differencing_step`):**
For any real phase `f : ℕ → ℝ`, interval `[a, b)` of length `b - a ≤ N`, and shift bound
`1 ≤ H ≤ N`,
`‖∑ n ∈ Ico a b, e(f n)‖ ^ 2 ≤ 2 * N ^ 2 / H + (4 * N / H) * ∑ h ∈ Ico 1 H, ‖∑ n ∈ Ico a (b - h), e(f(n + h) - f n)‖`. -/
theorem weyl_differencing_step (f : ℕ → ℝ) (a b : ℕ) {N H : ℕ}
    (hbN : b - a ≤ N) (hH1 : 1 ≤ H) (hHN : H ≤ N) :
    ‖∑ n ∈ Finset.Ico a b, expPhase (f n)‖ ^ 2 ≤
      2 * (N : ℝ) ^ 2 / (H : ℝ) +
        (4 * (N : ℝ) / (H : ℝ)) *
          ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), expPhase (f (n + h) - f n)‖ := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero, sq, zero_mul]
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hab_lt : a < b := by omega
  set len : ℕ := b - a
  have hL_le_N : len ≤ N := hbN
  have hb_eq : b = a + len := by omega
  let u : ℕ → ℂ := fun r => if H ≤ r ∧ r < H + len then expPhase (f (a + (r - H))) else 0
  have hshift_eq : ∀ h ∈ Finset.range H,
      (∑ k ∈ Finset.range (len + H), u (k + h)) = ∑ n ∈ Finset.Ico a b, expPhase (f n) := by
    intro h hh
    have hh_lt : h < H := Finset.mem_range.mp hh
    have hsplit1 : (∑ k ∈ Finset.range (len + H), u (k + h)) =
        ∑ k ∈ Finset.Ico (0 + (H - h)) (len + (H - h)), u (k + h) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro k hk
        simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
        omega
      · intro k hk hnot
        simp only [Finset.mem_range, Finset.mem_Ico] at hk hnot
        dsimp [u]
        split_ifs with hc
        · omega
        · rfl
    rw [hsplit1, ← Finset.sum_Ico_add' (fun k => u (k + h)) 0 len (H - h)]
    have hcongr : (∑ j ∈ Finset.Ico 0 len, u (j + (H - h) + h)) =
        ∑ j ∈ Finset.Ico 0 len, expPhase (f (a + j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < len := (Finset.mem_Ico.mp hj).2
      dsimp [u]
      split_ifs with hc
      · congr 2
        omega
      · omega
    have hlim : Finset.Ico a b = Finset.Ico (0 + a) (len + a) := by
      congr 1 <;> omega
    rw [hcongr, hlim, ← Finset.sum_Ico_add' (fun n => expPhase (f n)) 0 len a]
    refine Finset.sum_congr rfl fun j _ => by simp [add_comm]
  have hH_mul : (H : ℝ) * ‖∑ n ∈ Finset.Ico a b, expPhase (f n)‖ ≤
      ∑ k ∈ Finset.range (len + H), ‖∑ h ∈ Finset.range H, u (k + h)‖ := by
    have hid : ((H : ℂ) * ∑ n ∈ Finset.Ico a b, expPhase (f n)) =
        ∑ k ∈ Finset.range (len + H), ∑ h ∈ Finset.range H, u (k + h) := by
      rw [Finset.sum_comm, Finset.sum_congr rfl hshift_eq, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    have hn := congrArg norm hid
    rw [norm_mul, Complex.norm_natCast] at hn
    rw [hn]
    exact norm_sum_le _ _
  have hCS : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ico a b, expPhase (f n)‖ ^ 2 ≤
      ((len + H : ℕ) : ℝ) * ∑ k ∈ Finset.range (len + H), ‖∑ h ∈ Finset.range H, u (k + h)‖ ^ 2 := by
    have h1 : ((H : ℝ) * ‖∑ n ∈ Finset.Ico a b, expPhase (f n)‖) ^ 2 ≤
        (∑ k ∈ Finset.range (len + H), ‖∑ h ∈ Finset.range H, u (k + h)‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hH_mul 2
    have h2 := sq_sum_le_card_mul_sum_sq (Finset.range (len + H))
      (fun k => ‖∑ h ∈ Finset.range H, u (k + h)‖)
    rw [Finset.card_range] at h2
    nlinarith
  have hdiag : ∀ h ∈ Finset.range H,
      (∑ k ∈ Finset.range (len + H), ‖u (k + h)‖ ^ 2) = (len : ℝ) := by
    intro h hh
    have hh_lt : h < H := Finset.mem_range.mp hh
    have hsplit1 : (∑ k ∈ Finset.range (len + H), ‖u (k + h)‖ ^ 2) =
        ∑ k ∈ Finset.Ico (0 + (H - h)) (len + (H - h)), ‖u (k + h)‖ ^ 2 := by
      symm
      refine Finset.sum_subset (fun k hk => by
          simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega)
        (fun k hk hnot => by
          simp only [Finset.mem_range, Finset.mem_Ico] at hk hnot
          dsimp [u]
          split_ifs with hc
          · omega
          · simp)
    rw [hsplit1, ← Finset.sum_Ico_add' (fun k => ‖u (k + h)‖ ^ 2) 0 len (H - h)]
    have hones : (∑ j ∈ Finset.Ico 0 len, ‖u (j + (H - h) + h)‖ ^ 2) =
        ∑ _j ∈ Finset.Ico 0 len, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < len := (Finset.mem_Ico.mp hj).2
      dsimp [u]
      split_ifs with hc
      · rw [norm_expPhase, one_pow]
      · omega
    rw [hones]
    simp
  have hoff : ∀ h₁ h₂ : ℕ, h₂ < h₁ → h₁ < H →
      (∑ k ∈ Finset.range (len + H), u (k + h₁) * conj (u (k + h₂))) =
        ∑ n ∈ Finset.Ico a (b - (h₁ - h₂)), expPhase (f (n + (h₁ - h₂)) - f n) := by
    intro h₁ h₂ hh₂₁ hh₁
    set d : ℕ := h₁ - h₂
    by_cases hdL : len ≤ d
    · have hemp : Finset.Ico a (b - d) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp [u]
      split_ifs with hk1 hk2
      · omega
      · simp
      · simp
      · simp
    · have hsplit1 : (∑ k ∈ Finset.range (len + H), u (k + h₁) * conj (u (k + h₂))) =
          ∑ k ∈ Finset.Ico (0 + (H - h₂)) ((len - d) + (H - h₂)), u (k + h₁) * conj (u (k + h₂)) := by
        symm
        refine Finset.sum_subset (fun k hk => by
            simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega)
          (fun k hk hnot => by
            simp only [Finset.mem_range, Finset.mem_Ico] at hk hnot
            dsimp [u]
            split_ifs with hk1 hk2
            · omega
            · simp
            · simp
            · simp)
      rw [hsplit1, ← Finset.sum_Ico_add' (fun k => u (k + h₁) * conj (u (k + h₂))) 0 (len - d) (H - h₂)]
      have hcongr : (∑ j ∈ Finset.Ico 0 (len - d),
            u (j + (H - h₂) + h₁) * conj (u (j + (H - h₂) + h₂))) =
          ∑ j ∈ Finset.Ico 0 (len - d), expPhase (f (a + j + d) - f (a + j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < len - d := (Finset.mem_Ico.mp hj).2
        dsimp [u]
        split_ifs with hk1 hk2
        · rw [← expPhase_sub]
          congr 2
          · congr 1; omega
          · congr 1; omega
        · omega
        · omega
        · omega
      have hlim : Finset.Ico a (b - d) = Finset.Ico (0 + a) ((len - d) + a) := by
        congr 1 <;> omega
      rw [hcongr, hlim, ← Finset.sum_Ico_add' (fun n => expPhase (f (n + d) - f n)) 0 (len - d) a]
      refine Finset.sum_congr rfl fun j _ => by simp [add_comm, add_assoc]
  have hquad_le : (∑ k ∈ Finset.range (len + H), ‖∑ h ∈ Finset.range H, u (k + h)‖ ^ 2) ≤
      (H : ℝ) * (N : ℝ) +
        2 * (H : ℝ) * ∑ d ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ico a (b - d), expPhase (f (n + d) - f n)‖ := by
    simp_rw [norm_sum_range_sq_expand (fun h => u (_ + h)) H]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range (len + H)) (t := Finset.range H)]
    have hfirst : (∑ h ∈ Finset.range H, ∑ k ∈ Finset.range (len + H), ‖u (k + h)‖ ^ 2) ≤
        (H : ℝ) * (N : ℝ) := by
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hL_le_N) (Nat.cast_nonneg H)
    have hsecond : (∑ k ∈ Finset.range (len + H),
          2 * ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range h₁,
            (u (k + h₁) * conj (u (k + h₂))).re) ≤
        2 * (H : ℝ) * ∑ d ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ico a (b - d), expPhase (f (n + d) - f n)‖ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner_comm : (∑ h₁ ∈ Finset.range H, ∑ k ∈ Finset.range (len + H),
            ∑ h₂ ∈ Finset.range h₁, (u (k + h₁) * conj (u (k + h₂))).re) =
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range h₁,
            (∑ k ∈ Finset.range (len + H), u (k + h₁) * conj (u (k + h₂))).re := by
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ => (Complex.re_sum _ _).symm
      rw [hinner_comm]
      let S : ℕ → ℝ := fun d => ‖∑ n ∈ Finset.Ico a (b - d), expPhase (f (n + d) - f n)‖
      have hle1 : (∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range h₁,
            (∑ k ∈ Finset.range (len + H), u (k + h₁) * conj (u (k + h₂))).re) ≤
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range h₁, S (h₁ - h₂) := by
        refine Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => ?_
        rw [hoff h₁ h₂ (Finset.mem_range.mp hh₂) (Finset.mem_range.mp hh₁)]
        exact Complex.re_le_norm _
      have hswap := sum_range_triangle_swap (fun h₁ h₂ => S (h₁ - h₂)) H
      have hle2 : (∑ h₂ ∈ Finset.range H, ∑ h₁ ∈ Finset.Ico (h₂ + 1) H, S (h₁ - h₂)) ≤
          (H : ℝ) * ∑ d ∈ Finset.Ico 1 H, S d := by
        calc (∑ h₂ ∈ Finset.range H, ∑ h₁ ∈ Finset.Ico (h₂ + 1) H, S (h₁ - h₂))
            ≤ ∑ _h₂ ∈ Finset.range H, ∑ d ∈ Finset.Ico 1 H, S d := by
              refine Finset.sum_le_sum fun h₂ hh₂ => ?_
              have hh₂_lt : h₂ < H := Finset.mem_range.mp hh₂
              have hshift_d : (∑ h₁ ∈ Finset.Ico (h₂ + 1) H, S (h₁ - h₂)) =
                  ∑ d ∈ Finset.Ico 1 (H - h₂), S d := by
                have hrew_lim : Finset.Ico (h₂ + 1) H = Finset.Ico (1 + h₂) ((H - h₂) + h₂) := by
                  congr 1 <;> omega
                rw [hrew_lim, ← Finset.sum_Ico_add' (fun h₁ => S (h₁ - h₂)) 1 (H - h₂) h₂]
                refine Finset.sum_congr rfl fun d _ => by congr 1; omega
              rw [hshift_d]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
              intro d hd
              simp only [Finset.mem_Ico] at hd ⊢
              omega
          _ = (H : ℝ) * ∑ d ∈ Finset.Ico 1 H, S d := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hswap] at hle1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hle1.trans hle2) zero_le_two
    linarith
  have hLH_le : ((len + H : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    push_cast
    have h1 : (len : ℝ) ≤ (N : ℝ) := by exact_mod_cast hL_le_N
    have h2 : (H : ℝ) ≤ (N : ℝ) := by exact_mod_cast hHN
    linarith
  have htot : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ico a b, expPhase (f n)‖ ^ 2 ≤
      (2 * (N : ℝ)) * ((H : ℝ) * (N : ℝ) +
        2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ico a (b - h), expPhase (f (n + h) - f n)‖) := by
    have hquad_nonneg : 0 ≤ ∑ k ∈ Finset.range (len + H), ‖∑ h ∈ Finset.range H, u (k + h)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ico a b, expPhase (f n)‖ ^ 2
        ≤ ((len + H : ℕ) : ℝ) * ∑ k ∈ Finset.range (len + H), ‖∑ h ∈ Finset.range H, u (k + h)‖ ^ 2 := hCS
      _ ≤ (2 * (N : ℝ)) * ((H : ℝ) * (N : ℝ) +
            2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H,
              ‖∑ n ∈ Finset.Ico a (b - h), expPhase (f (n + h) - f n)‖) :=
          mul_le_mul hLH_le hquad_le hquad_nonneg (by positivity)
  rw [← le_div_iff₀' (sq_pos_of_pos hH_pos)] at htot
  refine htot.trans_eq ?_
  field_simp [hH_pos.ne']
  ring

/-- Iterated discrete forward difference of a sequence `f : ℕ → ℝ` along a shift list `hs`. -/
def iterDiffNat (f : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [], n => f n
  | h :: hs, n => iterDiffNat f hs (n + h) - iterDiffNat f hs n

/-- Iterated sum over `m`-tuples of integer shifts `hᵢ ∈ Ico 1 H`. -/
def shiftSum (H : ℕ) : ℕ → (List ℕ → ℝ) → ℝ
  | 0, Φ => Φ []
  | m + 1, Φ => shiftSum H m (fun hs => ∑ h ∈ Finset.Ico 1 H, Φ (h :: hs))

private lemma shiftSum_nonneg (H m : ℕ) {Φ : List ℕ → ℝ} (hΦ : ∀ hs, 0 ≤ Φ hs) :
    0 ≤ shiftSum H m Φ := by
  induction m generalizing Φ with
  | zero => exact hΦ []
  | succ m ih =>
    exact ih fun hs => Finset.sum_nonneg fun _ _ => hΦ _

private lemma shiftSum_mono_mem (H m : ℕ) {Φ Ψ : List ℕ → ℝ}
    (h : ∀ hs, hs.length = m → (∀ x ∈ hs, 1 ≤ x ∧ x < H) → Φ hs ≤ Ψ hs) :
    shiftSum H m Φ ≤ shiftSum H m Ψ := by
  induction m generalizing Φ Ψ with
  | zero => exact h [] rfl (by simp)
  | succ m ih =>
    refine ih fun hs hlen hmem => Finset.sum_le_sum fun x hx => ?_
    refine h (x :: hs) (by simp [hlen]) ?_
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Finset.mem_Ico.mp hx
    · exact hmem y hy'

private lemma shiftSum_add (H m : ℕ) (Φ Ψ : List ℕ → ℝ) :
    shiftSum H m (fun hs => Φ hs + Ψ hs) = shiftSum H m Φ + shiftSum H m Ψ := by
  induction m generalizing Φ Ψ with
  | zero => rfl
  | succ m ih =>
    simp only [shiftSum, Finset.sum_add_distrib]
    exact ih _ _

private lemma shiftSum_const_mul (H m : ℕ) (c : ℝ) (Φ : List ℕ → ℝ) :
    shiftSum H m (fun hs => c * Φ hs) = c * shiftSum H m Φ := by
  induction m generalizing Φ with
  | zero => rfl
  | succ m ih =>
    simp only [shiftSum, ← Finset.mul_sum]
    exact ih _

private lemma shiftSum_const_le (H m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    shiftSum H m (fun _ => c) ≤ (H : ℝ) ^ m * c := by
  induction m with
  | zero => simp [shiftSum]
  | succ m ih =>
    have hcard : ((Finset.Ico 1 H).card : ℝ) ≤ (H : ℝ) := by
      rw [Nat.card_Ico]
      exact_mod_cast Nat.sub_le H 1
    calc shiftSum H (m + 1) (fun _ => c)
        = shiftSum H m (fun _ => ((Finset.Ico 1 H).card : ℝ) * c) := by
          simp [shiftSum, Finset.sum_const, nsmul_eq_mul]
      _ = ((Finset.Ico 1 H).card : ℝ) * shiftSum H m (fun _ => c) := shiftSum_const_mul H m _ _
      _ ≤ (H : ℝ) * ((H : ℝ) ^ m * c) :=
          mul_le_mul hcard ih (shiftSum_nonneg H m fun _ => hc) (Nat.cast_nonneg H)
      _ = (H : ℝ) ^ (m + 1) * c := by ring

private lemma sq_shiftSum_le (H m : ℕ) (Φ : List ℕ → ℝ) :
    (shiftSum H m Φ) ^ 2 ≤ (H : ℝ) ^ m * shiftSum H m (fun hs => (Φ hs) ^ 2) := by
  induction m generalizing Φ with
  | zero => simp [shiftSum]
  | succ m ih =>
    have hcard : ((Finset.Ico 1 H).card : ℝ) ≤ (H : ℝ) := by
      rw [Nat.card_Ico]
      exact_mod_cast Nat.sub_le H 1
    calc (shiftSum H (m + 1) Φ) ^ 2
        ≤ (H : ℝ) ^ m * shiftSum H m (fun hs => (∑ h ∈ Finset.Ico 1 H, Φ (h :: hs)) ^ 2) :=
          ih _
      _ ≤ (H : ℝ) ^ m * shiftSum H m (fun hs => (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, (Φ (h :: hs)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (shiftSum_mono_mem H m fun hs _ _ => ?_) (by positivity)
          exact (sq_sum_le_card_mul_sum_sq _ _).trans
            (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = (H : ℝ) ^ (m + 1) * shiftSum H (m + 1) (fun hs => (Φ hs) ^ 2) := by
          rw [shiftSum_const_mul]
          simp only [shiftSum]
          ring

private lemma shiftSum_inv_prod (H m : ℕ) :
    shiftSum H m (fun hs => (hs.map (fun h : ℕ => 1 / (h : ℝ))).prod) =
      (∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ))) ^ m := by
  induction m with
  | zero => simp [shiftSum]
  | succ m ih =>
    have hstep : (fun hs : List ℕ => ∑ h ∈ Finset.Ico 1 H, ((h :: hs).map (fun x : ℕ => 1 / (x : ℝ))).prod) =
        (fun hs : List ℕ => (∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ))) * (hs.map (fun x : ℕ => 1 / (x : ℝ))).prod) := by
      ext hs
      simp only [List.map_cons, List.prod_cons, ← Finset.sum_mul]
    change shiftSum H m (fun hs => ∑ h ∈ Finset.Ico 1 H, ((h :: hs).map (fun x : ℕ => 1 / (x : ℝ))).prod) = _
    rw [hstep, shiftSum_const_mul, ih, pow_succ']

/-- Recursive constant `(8 : ℝ) ^ (2 ^ m - 1)` in `m`-fold `2^m`-power Weyl differencing. -/
def weylConst : ℕ → ℝ
  | 0 => 1
  | m + 1 => 8 * (weylConst m) ^ 2

theorem weylConst_pos (m : ℕ) : 0 < weylConst m := by
  induction m with
  | zero => norm_num [weylConst]
  | succ m ih => simp [weylConst]; positivity

theorem weylConst_eq (m : ℕ) : weylConst m = (8 : ℝ) ^ (2 ^ m - 1) := by
  induction m with
  | zero => norm_num [weylConst]
  | succ m ih =>
    have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hexp : (2 ^ m - 1) * 2 + 1 = 2 ^ (m + 1) - 1 := by
      have : 2 ^ (m + 1) = 2 ^ m * 2 := by ring
      omega
    rw [weylConst, ih, ← pow_mul, ← pow_succ', hexp]

theorem weylConst_le_eight_pow (m : ℕ) : weylConst m ≤ (8 : ℝ) ^ (2 ^ m) := by
  rw [weylConst_eq]
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le (2 ^ m) 1)

/-- **`m`-Fold Iterated Weyl–Cauchy–Schwarz Inequality (`weyl_iterated_bound`):**
For every `m ≥ 1`, `b - a ≤ N`, and `1 ≤ H ≤ N`,
`‖∑ n ∈ Ico a b, e(f n)‖ ^ (2 ^ m) ≤ weylConst m * (N ^ (2 ^ m) / H + (N ^ (2 ^ m - 1) / H ^ m) * shiftSum H m (fun hs => ‖∑ n ∈ Ico a (b - hs.sum), e(iterDiffNat f hs n)‖))`. -/
theorem weyl_iterated_bound (f : ℕ → ℝ) (a b : ℕ) {N H : ℕ}
    (hbN : b - a ≤ N) (hH1 : 1 ≤ H) (hHN : H ≤ N) {m : ℕ} (hm : 1 ≤ m) :
    ‖∑ n ∈ Finset.Ico a b, expPhase (f n)‖ ^ (2 ^ m) ≤
      weylConst m *
        ((N : ℝ) ^ (2 ^ m) / (H : ℝ) +
          ((N : ℝ) ^ (2 ^ m - 1) / (H : ℝ) ^ m) *
            shiftSum H m (fun hs =>
              ‖∑ n ∈ Finset.Ico a (b - hs.sum), expPhase (iterDiffNat f hs n)‖)) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hH_ge_one : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k with
  | zero =>
    have hstep := weyl_differencing_step f a b hbN hH1 hHN
    have hsum_eq : (∑ h ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ico a (b - (h :: []).sum), expPhase (iterDiffNat f [h] n)‖) =
        ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), expPhase (f (n + h) - f n)‖ := by
      refine Finset.sum_congr rfl fun h _ => ?_
      simp [iterDiffNat]
    simp only [zero_add, pow_one, weylConst, one_pow, mul_one, shiftSum]
    rw [hsum_eq]
    norm_num
    have hsum_nn : 0 ≤ ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Ico a (b - h), expPhase (f (n + h) - f n)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h1 : 0 ≤ (N : ℝ) ^ 2 / (H : ℝ) := by positivity
    have h2 : 0 ≤ ((N : ℝ) / (H : ℝ)) * ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Ico a (b - h), expPhase (f (n + h) - f n)‖ := by positivity
    simp only [mul_div_assoc] at hstep ⊢
    linarith
  | succ k ih =>
    set j : ℕ := k + 1
    have hj_pow : 2 ≤ 2 ^ j := by
      have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ j)
      simpa using this
    let Φ : List ℕ → ℝ := fun hs =>
      ‖∑ n ∈ Finset.Ico a (b - hs.sum), expPhase (iterDiffNat f hs n)‖
    let X : ℝ := (N : ℝ) ^ (2 ^ j) / (H : ℝ)
    let Y : ℝ := ((N : ℝ) ^ (2 ^ j - 1) / (H : ℝ) ^ j) * shiftSum H j Φ
    have hX_nn : 0 ≤ X := by dsimp [X]; positivity
    have hY_nn : 0 ≤ Y := by
      dsimp [Y]
      exact mul_nonneg (by positivity) (shiftSum_nonneg H j fun _ => norm_nonneg _)
    have hsq_lhs : ‖∑ n ∈ Finset.Ico a b, expPhase (f n)‖ ^ (2 ^ (j + 1)) ≤
        (weylConst j) ^ 2 * (2 * X ^ 2 + 2 * Y ^ 2) := by
      have hpow_rw : 2 ^ (j + 1) = (2 ^ j) * 2 := by ring
      rw [hpow_rw, pow_mul]
      have h1 : (‖∑ n ∈ Finset.Ico a b, expPhase (f n)‖ ^ (2 ^ j)) ^ 2 ≤
          (weylConst j * (X + Y)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih 2
      have h2 : (X + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by
        nlinarith [sq_nonneg (X - Y)]
      have h3 : (weylConst j * (X + Y)) ^ 2 = (weylConst j) ^ 2 * (X + Y) ^ 2 := by ring
      rw [h3] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    have hX_sq : 2 * X ^ 2 ≤ 2 * ((N : ℝ) ^ (2 ^ (j + 1)) / (H : ℝ)) := by
      dsimp [X]
      have hN_pow : ((N : ℝ) ^ (2 ^ j)) ^ 2 = (N : ℝ) ^ (2 ^ (j + 1)) := by
        rw [← pow_mul, show (2 ^ j) * 2 = 2 ^ (j + 1) by ring]
      have hH_sq : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
      calc 2 * ((N : ℝ) ^ (2 ^ j) / (H : ℝ)) ^ 2
          = 2 * ((N : ℝ) ^ (2 ^ (j + 1)) / (H : ℝ) ^ 2) := by rw [div_pow, hN_pow]
        _ ≤ 2 * ((N : ℝ) ^ (2 ^ (j + 1)) / (H : ℝ)) := by gcongr
    have hY_sq : 2 * Y ^ 2 ≤
        4 * ((N : ℝ) ^ (2 ^ (j + 1)) / (H : ℝ)) +
          8 * (((N : ℝ) ^ (2 ^ (j + 1) - 1) / (H : ℝ) ^ (j + 1)) *
            shiftSum H (j + 1) Φ) := by
      have hcs := sq_shiftSum_le H j Φ
      have hpoint : ∀ hs : List ℕ,
          (Φ hs) ^ 2 ≤ 2 * (N : ℝ) ^ 2 / (H : ℝ) +
            (4 * (N : ℝ) / (H : ℝ)) * ∑ h ∈ Finset.Ico 1 H, Φ (h :: hs) := by
        intro hs
        have hstep := weyl_differencing_step (iterDiffNat f hs) a (b - hs.sum)
          (by omega : (b - hs.sum) - a ≤ N) hH1 hHN
        have hcongr : (∑ h ∈ Finset.Ico 1 H,
              ‖∑ n ∈ Finset.Ico a ((b - hs.sum) - h),
                expPhase (iterDiffNat f hs (n + h) - iterDiffNat f hs n)‖) =
            ∑ h ∈ Finset.Ico 1 H, Φ (h :: hs) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          dsimp [Φ, iterDiffNat]
          rw [Nat.sub_sub, add_comm hs.sum h]
        rwa [hcongr] at hstep
      have hshift_le : shiftSum H j (fun hs => (Φ hs) ^ 2) ≤
          (H : ℝ) ^ j * (2 * (N : ℝ) ^ 2 / (H : ℝ)) +
            (4 * (N : ℝ) / (H : ℝ)) * shiftSum H (j + 1) Φ := by
        calc shiftSum H j (fun hs => (Φ hs) ^ 2)
            ≤ shiftSum H j (fun hs =>
                2 * (N : ℝ) ^ 2 / (H : ℝ) +
                  (4 * (N : ℝ) / (H : ℝ)) * ∑ h ∈ Finset.Ico 1 H, Φ (h :: hs)) :=
              shiftSum_mono_mem H j fun hs _ _ => hpoint hs
          _ = shiftSum H j (fun _ => 2 * (N : ℝ) ^ 2 / (H : ℝ)) +
                (4 * (N : ℝ) / (H : ℝ)) * shiftSum H (j + 1) Φ := by
              rw [shiftSum_add, shiftSum_const_mul]
              rfl
          _ ≤ (H : ℝ) ^ j * (2 * (N : ℝ) ^ 2 / (H : ℝ)) +
                (4 * (N : ℝ) / (H : ℝ)) * shiftSum H (j + 1) Φ := by
              gcongr
              exact shiftSum_const_le H j (by positivity)
      have hN_exp1 : (2 ^ j - 1) * 2 + 2 = 2 ^ (j + 1) := by
        have : 2 ^ (j + 1) = 2 ^ j * 2 := by ring
        omega
      have hN_exp2 : (2 ^ j - 1) * 2 + 1 = 2 ^ (j + 1) - 1 := by
        have : 2 ^ (j + 1) = 2 ^ j * 2 := by ring
        omega
      calc 2 * Y ^ 2
          = 2 * ((N : ℝ) ^ (2 ^ j - 1)) ^ 2 / ((H : ℝ) ^ j) ^ 2 * (shiftSum H j Φ) ^ 2 := by
            dsimp [Y]; ring
        _ ≤ 2 * ((N : ℝ) ^ (2 ^ j - 1)) ^ 2 / ((H : ℝ) ^ j) ^ 2 *
              ((H : ℝ) ^ j * shiftSum H j (fun hs => (Φ hs) ^ 2)) := by
            gcongr
        _ = (2 * (N : ℝ) ^ ((2 ^ j - 1) * 2) / (H : ℝ) ^ j) *
              shiftSum H j (fun hs => (Φ hs) ^ 2) := by
            rw [← pow_mul]
            field_simp [hH_pos.ne']
        _ ≤ (2 * (N : ℝ) ^ ((2 ^ j - 1) * 2) / (H : ℝ) ^ j) *
              ((H : ℝ) ^ j * (2 * (N : ℝ) ^ 2 / (H : ℝ)) +
                (4 * (N : ℝ) / (H : ℝ)) * shiftSum H (j + 1) Φ) := by
            gcongr
        _ = 4 * (((N : ℝ) ^ ((2 ^ j - 1) * 2) * (N : ℝ) ^ 2) / (H : ℝ)) +
              8 * ((((N : ℝ) ^ ((2 ^ j - 1) * 2) * (N : ℝ)) / ((H : ℝ) ^ j * (H : ℝ))) *
                shiftSum H (j + 1) Φ) := by
            field_simp [hH_pos.ne']
            ring
        _ = 4 * ((N : ℝ) ^ (2 ^ (j + 1)) / (H : ℝ)) +
              8 * (((N : ℝ) ^ (2 ^ (j + 1) - 1) / (H : ℝ) ^ (j + 1)) *
                shiftSum H (j + 1) Φ) := by
            rw [← pow_add, hN_exp1, ← pow_succ, hN_exp2, ← pow_succ]
    have hsum_XY : 2 * X ^ 2 + 2 * Y ^ 2 ≤
        8 * ((N : ℝ) ^ (2 ^ (j + 1)) / (H : ℝ) +
          ((N : ℝ) ^ (2 ^ (j + 1) - 1) / (H : ℝ) ^ (j + 1)) * shiftSum H (j + 1) Φ) := by
      have hpos1 : 0 ≤ (N : ℝ) ^ (2 ^ (j + 1)) / (H : ℝ) := by positivity
      linarith
    have hwc_succ : weylConst (j + 1) = 8 * (weylConst j) ^ 2 := rfl
    calc ‖∑ n ∈ Finset.Ico a b, expPhase (f n)‖ ^ (2 ^ (j + 1))
        ≤ (weylConst j) ^ 2 * (2 * X ^ 2 + 2 * Y ^ 2) := hsq_lhs
      _ ≤ (weylConst j) ^ 2 *
            (8 * ((N : ℝ) ^ (2 ^ (j + 1)) / (H : ℝ) +
              ((N : ℝ) ^ (2 ^ (j + 1) - 1) / (H : ℝ) ^ (j + 1)) * shiftSum H (j + 1) Φ)) :=
          mul_le_mul_of_nonneg_left hsum_XY (sq_nonneg _)
      _ = weylConst (j + 1) *
            ((N : ℝ) ^ (2 ^ (j + 1)) / (H : ℝ) +
              ((N : ℝ) ^ (2 ^ (j + 1) - 1) / (H : ℝ) ^ (j + 1)) * shiftSum H (j + 1) Φ) := by
          rw [hwc_succ]
          ring

/-- Sign-normalized iterated difference of `(k - 1)! / x ^ k` (`k ≥ 1`) along `hs : List ℕ`,
which remains strictly positive and strictly decreasing on `(0, ∞)`. -/
def posInvDiff (k : ℕ) : List ℕ → ℝ → ℝ
  | [], x => ((Nat.factorial (k - 1) : ℕ) : ℝ) / x ^ k
  | h :: hs, x => posInvDiff k hs x - posInvDiff k hs (x + (h : ℝ))

private lemma hasDerivAt_posInvDiff (k : ℕ) (hk : 1 ≤ k) (hs : List ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (posInvDiff k hs) (-posInvDiff (k + 1) hs x) x := by
  induction hs generalizing k x with
  | nil =>
    dsimp [posInvDiff]
    have hpow : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * x ^ (k - 1)) x :=
      hasDerivAt_pow k x
    have hx_pow_ne : x ^ k ≠ 0 := pow_ne_zero k hx.ne'
    have hdiv := (hasDerivAt_const x ((Nat.factorial (k - 1) : ℕ) : ℝ)).div hpow hx_pow_ne
    convert hdiv using 1
    simp only [zero_mul, zero_sub]
    have hfac : (Nat.factorial k : ℝ) = ((Nat.factorial (k - 1) : ℕ) : ℝ) * (k : ℝ) := by
      cases k with
      | zero => omega
      | succ k' =>
        simp [Nat.factorial_succ]
        ring
    have hpow2 : (x ^ k) ^ 2 = x ^ (k + 1) * x ^ (k - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hxk1 : x ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hx.ne'
    rw [hfac, hpow2]
    field_simp [hx_pow_ne, hxk1]
  | cons h hs ih =>
    have hx_add : 0 < x + (h : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) h]
    have h1 := ih k hk hx
    have h2 : HasDerivAt (fun t : ℝ => posInvDiff k hs (t + (h : ℝ)))
        (-posInvDiff (k + 1) hs (x + (h : ℝ))) x :=
      HasDerivAt.comp_add_const x (h : ℝ) (ih k hk hx_add)
    have hsub : HasDerivAt (fun t : ℝ => posInvDiff k hs t - posInvDiff k hs (t + (h : ℝ)))
        (-posInvDiff (k + 1) hs x - (-posInvDiff (k + 1) hs (x + (h : ℝ)))) x :=
      h1.fun_sub h2
    have hdef : posInvDiff k (h :: hs) =
        fun t : ℝ => posInvDiff k hs t - posInvDiff k hs (t + (h : ℝ)) := rfl
    have hval : -posInvDiff (k + 1) (h :: hs) x =
        -posInvDiff (k + 1) hs x - (-posInvDiff (k + 1) hs (x + (h : ℝ))) := by
      dsimp [posInvDiff]; ring
    rwa [hdef, hval]

private lemma list_map_natCast_prod_nonneg (hs : List ℕ) :
    0 ≤ (hs.map (fun y : ℕ => (y : ℝ))).prod :=
  List.prod_nonneg (by
    intro r hr
    rcases List.mem_map.mp hr with ⟨y, _, rfl⟩
    exact Nat.cast_nonneg y)

private lemma posInvDiff_bounds (k : ℕ) (hk : 1 ≤ k) (hs : List ℕ)
    (hpos : ∀ h ∈ hs, 1 ≤ h) {x : ℝ} (hx : 0 < x) :
    (hs.map (fun h : ℕ => (h : ℝ))).prod * ((Nat.factorial (k + hs.length - 1) : ℕ) : ℝ) /
        (x + (hs.sum : ℝ)) ^ (k + hs.length) ≤ posInvDiff k hs x ∧
      posInvDiff k hs x ≤
        (hs.map (fun h : ℕ => (h : ℝ))).prod * ((Nat.factorial (k + hs.length - 1) : ℕ) : ℝ) /
          x ^ (k + hs.length) := by
  induction hs generalizing k x with
  | nil =>
    simp [posInvDiff]
  | cons h hs ih =>
    have hh1 : 1 ≤ h := hpos h (List.mem_cons_self)
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hmem : ∀ y ∈ hs, 1 ≤ y := fun y hy => hpos y (List.mem_cons_of_mem h hy)
    have hlt : x < x + (h : ℝ) := by linarith
    have hcont : ContinuousOn (posInvDiff k hs) (Icc x (x + (h : ℝ))) := by
      intro y hy
      exact (hasDerivAt_posInvDiff k hk hs (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Ioo x (x + (h : ℝ)),
        HasDerivAt (posInvDiff k hs) (-posInvDiff (k + 1) hs y) y := by
      intro y hy
      exact hasDerivAt_posInvDiff k hk hs (lt_trans hx hy.1)
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (posInvDiff k hs)
      (fun y => -posInvDiff (k + 1) hs y) hlt hcont hderiv
    have hdiff : posInvDiff k (h :: hs) x = (h : ℝ) * posInvDiff (k + 1) hs ξ := by
      dsimp [posInvDiff]
      have hsub : (x + (h : ℝ)) - x = (h : ℝ) := by ring
      rw [hsub, eq_div_iff hh_pos.ne'] at hEq
      linarith
    have hξ_pos : 0 < ξ := lt_trans hx hξ.1
    obtain ⟨hL_ih, hU_ih⟩ := ih (k + 1) (by omega) hmem hξ_pos
    rw [hdiff]
    have hlen_eq : k + (h :: hs).length = k + 1 + hs.length := by
      simp [List.length_cons]
      omega
    have hlen_sub : k + (h :: hs).length - 1 = k + 1 + hs.length - 1 := by omega
    have hprod_eq : ((h :: hs).map (fun y : ℕ => (y : ℝ))).prod =
        (h : ℝ) * (hs.map (fun y : ℕ => (y : ℝ))).prod := by
      simp
    have hsum_le : ξ + (hs.sum : ℝ) ≤ x + ((h :: hs).sum : ℝ) := by
      simp only [List.sum_cons, Nat.cast_add]
      linarith [hξ.2]
    have hξ_sum_pos : 0 < ξ + (hs.sum : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) hs.sum]
    have hnum_nn : 0 ≤ (hs.map (fun y : ℕ => (y : ℝ))).prod *
        ((Nat.factorial (k + 1 + hs.length - 1) : ℕ) : ℝ) :=
      mul_nonneg (list_map_natCast_prod_nonneg hs) (Nat.cast_nonneg _)
    constructor
    · calc ((h :: hs).map (fun y : ℕ => (y : ℝ))).prod *
            ((Nat.factorial (k + (h :: hs).length - 1) : ℕ) : ℝ) /
              (x + ((h :: hs).sum : ℝ)) ^ (k + (h :: hs).length)
          = (h : ℝ) * ((hs.map (fun y : ℕ => (y : ℝ))).prod *
              ((Nat.factorial (k + 1 + hs.length - 1) : ℕ) : ℝ) /
                (x + ((h :: hs).sum : ℝ)) ^ (k + 1 + hs.length)) := by
            rw [hprod_eq, hlen_sub, hlen_eq]
            ring
        _ ≤ (h : ℝ) * ((hs.map (fun y : ℕ => (y : ℝ))).prod *
              ((Nat.factorial (k + 1 + hs.length - 1) : ℕ) : ℝ) /
                (ξ + (hs.sum : ℝ)) ^ (k + 1 + hs.length)) := by
            gcongr
        _ ≤ (h : ℝ) * posInvDiff (k + 1) hs ξ := by
            gcongr
    · calc (h : ℝ) * posInvDiff (k + 1) hs ξ
          ≤ (h : ℝ) * ((hs.map (fun y : ℕ => (y : ℝ))).prod *
              ((Nat.factorial (k + 1 + hs.length - 1) : ℕ) : ℝ) /
                ξ ^ (k + 1 + hs.length)) := by
            gcongr
        _ ≤ (h : ℝ) * ((hs.map (fun y : ℕ => (y : ℝ))).prod *
              ((Nat.factorial (k + 1 + hs.length - 1) : ℕ) : ℝ) /
                x ^ (k + 1 + hs.length)) := by
            gcongr
            exact hξ.1.le
        _ = ((h :: hs).map (fun y : ℕ => (y : ℝ))).prod *
              ((Nat.factorial (k + (h :: hs).length - 1) : ℕ) : ℝ) /
                x ^ (k + (h :: hs).length) := by
            rw [hprod_eq, hlen_sub, hlen_eq]
            ring

/-- Iterated forward difference of `Real.log` on `ℝ`, matching `iterDiffNat (fun n => Real.log n)` on `ℕ`. -/
def iterLogDiff : List ℕ → ℝ → ℝ
  | [], x => Real.log x
  | h :: hs, x => iterLogDiff hs (x + (h : ℝ)) - iterLogDiff hs x

private lemma iterLogDiff_natCast (hs : List ℕ) (n : ℕ) :
    iterLogDiff hs (n : ℝ) = iterDiffNat (fun m : ℕ => Real.log (m : ℝ)) hs n := by
  induction hs generalizing n with
  | nil => rfl
  | cons h hs ih =>
    simp only [iterLogDiff, iterDiffNat, ← ih, Nat.cast_add]

private lemma hasDerivAt_sign_iterLogDiff (hs : List ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ hs.length * iterLogDiff hs t)
      (posInvDiff 1 hs x) x := by
  induction hs generalizing x with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul, iterLogDiff, posInvDiff,
      Nat.sub_self, Nat.factorial_zero, Nat.cast_one, pow_one, one_div]
    exact Real.hasDerivAt_log hx.ne'
  | cons h hs ih =>
    have hx_add : 0 < x + (h : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) h]
    have h1 : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ hs.length * iterLogDiff hs (t + (h : ℝ)))
        (posInvDiff 1 hs (x + (h : ℝ))) x :=
      HasDerivAt.comp_add_const x (h : ℝ) (ih hx_add)
    have h2 := ih hx
    have hfun : (fun t : ℝ => (-1 : ℝ) ^ (h :: hs).length * iterLogDiff (h :: hs) t) =
        (fun t : ℝ => (-1 : ℝ) ^ hs.length * iterLogDiff hs t -
          (-1 : ℝ) ^ hs.length * iterLogDiff hs (t + (h : ℝ))) := by
      ext t
      simp only [List.length_cons, pow_succ, iterLogDiff]
      ring
    rw [hfun]
    have hval : posInvDiff 1 (h :: hs) x =
        posInvDiff 1 hs x - posInvDiff 1 hs (x + (h : ℝ)) := rfl
    rw [hval]
    exact h2.fun_sub h1

/-- Sign-normalized step difference `(-1)^m * (iterLogDiff hs (x + 1) - iterLogDiff hs x)` (`m = hs.length`),
which satisfies exact factorial MVT bounds and is strictly antitone on `(0, ∞)`. -/
theorem sign_iterLogDiff_step_bounds (hs : List ℕ) (hpos : ∀ h ∈ hs, 1 ≤ h) {x : ℝ} (hx : 0 < x) :
    let m := hs.length
    (hs.map (fun h : ℕ => (h : ℝ))).prod * ((Nat.factorial m : ℕ) : ℝ) /
        (x + 1 + (hs.sum : ℝ)) ^ (m + 1) ≤
      (-1 : ℝ) ^ m * (iterLogDiff hs (x + 1) - iterLogDiff hs x) ∧
    (-1 : ℝ) ^ m * (iterLogDiff hs (x + 1) - iterLogDiff hs x) ≤
      (hs.map (fun h : ℕ => (h : ℝ))).prod * ((Nat.factorial m : ℕ) : ℝ) /
        x ^ (m + 1) := by
  intro m
  let F : ℝ → ℝ := fun t => (-1 : ℝ) ^ hs.length * iterLogDiff hs t
  have hlt : x < x + 1 := by linarith
  have hcont : ContinuousOn F (Icc x (x + 1)) := by
    intro y hy
    exact (hasDerivAt_sign_iterLogDiff hs (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ y ∈ Ioo x (x + 1), HasDerivAt F (posInvDiff 1 hs y) y := by
    intro y hy
    exact hasDerivAt_sign_iterLogDiff hs (lt_trans hx hy.1)
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope F (posInvDiff 1 hs) hlt hcont hderiv
  have hdiff : (-1 : ℝ) ^ m * (iterLogDiff hs (x + 1) - iterLogDiff hs x) = posInvDiff 1 hs ξ := by
    have hsub : (x + 1) - x = 1 := by ring
    rw [hsub, div_one] at hEq
    dsimp [F, m] at hEq ⊢
    linarith
  rw [hdiff]
  have hξ_pos : 0 < ξ := lt_trans hx hξ.1
  obtain ⟨hL, hU⟩ := posInvDiff_bounds 1 le_rfl hs hpos hξ_pos
  have hm1 : 1 + hs.length - 1 = m := by dsimp [m]; omega
  have hm2 : 1 + hs.length = m + 1 := by dsimp [m]; omega
  rw [hm1, hm2] at hL hU
  have hξ_sum_pos : 0 < ξ + (hs.sum : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) hs.sum]
  have hsum_le : ξ + (hs.sum : ℝ) ≤ x + 1 + (hs.sum : ℝ) := by linarith [hξ.2]
  have hnum_nn : 0 ≤ (hs.map (fun h : ℕ => (h : ℝ))).prod * ((Nat.factorial m : ℕ) : ℝ) :=
    mul_nonneg (list_map_natCast_prod_nonneg hs) (Nat.cast_nonneg _)
  constructor
  · exact le_trans (div_le_div_of_nonneg_left hnum_nn
      (pow_pos hξ_sum_pos _) (pow_le_pow_left₀ hξ_sum_pos.le hsum_le _)) hL
  · exact le_trans hU (div_le_div_of_nonneg_left hnum_nn
      (pow_pos hx _) (pow_le_pow_left₀ hx.le hξ.1.le _))

theorem sign_iterLogDiff_step_antitone (hs : List ℕ) (hpos : ∀ h ∈ hs, 1 ≤ h) :
    AntitoneOn (fun x : ℝ => (-1 : ℝ) ^ hs.length * (iterLogDiff hs (x + 1) - iterLogDiff hs x))
      (Ioi (0 : ℝ)) := by
  let G : ℝ → ℝ := fun x => (-1 : ℝ) ^ hs.length * (iterLogDiff hs (x + 1) - iterLogDiff hs x)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G (-posInvDiff 1 (1 :: hs) x) x := by
    intro x (hx : 0 < x)
    have hx1 : 0 < x + 1 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ hs.length * iterLogDiff hs (t + 1))
        (posInvDiff 1 hs (x + 1)) x :=
      HasDerivAt.comp_add_const x (1 : ℝ) (hasDerivAt_sign_iterLogDiff hs hx1)
    have h2 := hasDerivAt_sign_iterLogDiff hs hx
    have hfun : G = fun t => (-1 : ℝ) ^ hs.length * iterLogDiff hs (t + 1) -
        (-1 : ℝ) ^ hs.length * iterLogDiff hs t := by
      ext t; dsimp [G]; ring
    rw [hfun]
    have hval : -posInvDiff 1 (1 :: hs) x =
        posInvDiff 1 hs (x + 1) - posInvDiff 1 hs x := by
      dsimp [posInvDiff]; push_cast; ring
    rw [hval]
    exact h1.fun_sub h2
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(hderiv x hx).deriv]
    have hmem1 : ∀ h ∈ (1 :: hs), 1 ≤ h := by
      intro h hh
      rcases List.mem_cons.mp hh with rfl | hh'
      · exact le_rfl
      · exact hpos h hh'
    obtain ⟨hL, _⟩ := posInvDiff_bounds 1 le_rfl (1 :: hs) hmem1 hx
    have hprod_nn : 0 ≤ ((1 :: hs).map (fun y : ℕ => (y : ℝ))).prod :=
      list_map_natCast_prod_nonneg (1 :: hs)
    have hpos_rhs : 0 ≤ ((1 :: hs).map (fun y : ℕ => (y : ℝ))).prod *
        ((Nat.factorial (1 + (1 :: hs).length - 1) : ℕ) : ℝ) /
          (x + ((1 :: hs).sum : ℝ)) ^ (1 + (1 :: hs).length) := by
      have hx_pos : 0 < x + ((1 :: hs).sum : ℝ) := by
        have : (0 : ℝ) ≤ ((1 :: hs).sum : ℝ) := Nat.cast_nonneg _
        linarith [show (0 : ℝ) < x from hx]
      positivity
    linarith

private lemma sum_Ico_one_div_le (H : ℕ) (hH : 1 ≤ H) :
    (∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ))) ≤ 1 + Real.log (H : ℝ) := by
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, H = K + 1 := ⟨H - 1, by omega⟩
  clear hH
  induction K with
  | zero =>
    simp
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0
      rw [show 0 + 1 + 1 = 2 from rfl, Finset.sum_Ico_succ_top (by omega : 1 ≤ 1),
        Finset.Ico_self, Finset.sum_empty, zero_add]
      norm_num
      exact Real.log_nonneg (by norm_num)
    · have hK1 : 1 ≤ K := by omega
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K + 1 by omega)
      have htele : ∀ m : ℕ, 1 ≤ m →
          (∑ h ∈ Finset.Ico 1 (m + 1), (1 / (h : ℝ))) ≤ 1 + Real.log (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases hm0 : m = 0
          · subst hm0
            rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty]
            simp
          · have hm1 : 1 ≤ m := by omega
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
            rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
            have hstep := (log_add_one_sub_log_bounds hm_pos).1
            have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            linarith [ihm hm1]
      have hbase := htele (K + 1) (by omega)
      have hmono : Real.log ((K + 1 : ℕ) : ℝ) ≤ Real.log ((K + 1 + 1 : ℕ) : ℝ) :=
        Real.log_le_log hK1_pos (by exact_mod_cast Nat.le_succ (K + 1))
      linarith

private lemma two_pow_le_two_mul_factorial (m : ℕ) :
    (2 : ℝ) ^ m ≤ 2 * ((Nat.factorial m : ℕ) : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; norm_num
    · have hm2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 1 by omega)
      calc (2 : ℝ) ^ (m + 1)
          = 2 * (2 : ℝ) ^ m := pow_succ' 2 m
        _ ≤ ((m + 1 : ℕ) : ℝ) * (2 * ((Nat.factorial m : ℕ) : ℝ)) :=
            mul_le_mul hm2 ih (by positivity) (by positivity)
        _ = 2 * ((Nat.factorial (m + 1) : ℕ) : ℝ) := by
            rw [Nat.factorial_succ]
            push_cast
            ring

private lemma norm_sum_expPhase_sign_pow_eq (S : Finset ℕ) (m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    ‖∑ n ∈ S, expPhase (c * f n)‖ =
      ‖∑ n ∈ S, expPhase (c * ((-1 : ℝ) ^ m * f n))‖ := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have h1 : (-1 : ℝ) ^ (2 * q) = 1 := by
      rw [pow_mul]
      norm_num
    simp [h1]
  · have h1 : (-1 : ℝ) ^ (2 * q + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have hconj : (∑ n ∈ S, expPhase (c * f n)) =
        conj (∑ n ∈ S, expPhase (c * ((-1 : ℝ) ^ (2 * q + 1) * f n))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [h1, conj_expPhase]
      congr 1
      ring
    rw [hconj, Complex.norm_conj]

private lemma prod_natCast_mul_prod_inv_eq_one (hs : List ℕ) (hpos : ∀ h ∈ hs, 1 ≤ h) :
    (hs.map (fun h : ℕ => (h : ℝ))).prod * (hs.map (fun h : ℕ => 1 / (h : ℝ))).prod = 1 := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    have hh1 : 1 ≤ h := hpos h List.mem_cons_self
    have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
    have hih := ih (fun y hy => hpos y (List.mem_cons_of_mem h hy))
    simp only [List.map_cons, List.prod_cons]
    calc ((h : ℝ) * (hs.map (fun y : ℕ => (y : ℝ))).prod) *
          ((1 / (h : ℝ)) * (hs.map (fun y : ℕ => 1 / (y : ℝ))).prod)
        = ((h : ℝ) * (1 / (h : ℝ))) *
            ((hs.map (fun y : ℕ => (y : ℝ))).prod * (hs.map (fun y : ℕ => 1 / (y : ℝ))).prod) := by
          ring
      _ = 1 * 1 := by rw [mul_one_div_cancel hh_ne, hih]
      _ = 1 := one_mul 1

private lemma prod_natCast_le_pow (hs : List ℕ) (H : ℕ) (hmem : ∀ h ∈ hs, 1 ≤ h ∧ h < H) :
    (hs.map (fun h : ℕ => (h : ℝ))).prod ≤ (H : ℝ) ^ hs.length := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    have hh_lt : h < H := (hmem h List.mem_cons_self).2
    have hh_le : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh_lt.le
    have hih := ih (fun y hy => hmem y (List.mem_cons_of_mem h hy))
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul hh_le hih (list_map_natCast_prod_nonneg hs) (Nat.cast_nonneg H)

private lemma norm_sum_expPhase_iterDiffNat_log_le {a b N H m : ℕ} {T : ℝ}
    (hN2 : 2 ≤ N) (haN : N ≤ a) (hb2N : b ≤ 2 * N) (_hH1 : 1 ≤ H)
    (_hm1 : 1 ≤ m) (hT : 0 < T)
    (hH_cond : (H : ℝ) ^ m ≤ (2 / ((Nat.factorial m : ℕ) : ℝ)) * (N : ℝ) ^ (m + 1) / T)
    (hs : List ℕ) (hlen : hs.length = m) (hmem : ∀ h ∈ hs, 1 ≤ h ∧ h < H) :
    ‖∑ n ∈ Finset.Ico a (b - hs.sum),
        expPhase ((T / (2 * Real.pi)) * iterDiffNat (fun k : ℕ => Real.log (k : ℝ)) hs n)‖ ≤
      32 * ((N : ℝ) ^ (m + 1) / T) * (hs.map (fun h : ℕ => 1 / (h : ℝ))).prod := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpos_hs : ∀ h ∈ hs, 1 ≤ h := fun h hh => (hmem h hh).1
  have hfac_pos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) :=
    by exact_mod_cast Nat.factorial_pos m
  let P : ℝ := (hs.map (fun h : ℕ => (h : ℝ))).prod
  let Pinv : ℝ := (hs.map (fun h : ℕ => 1 / (h : ℝ))).prod
  have hPPinv : P * Pinv = 1 := prod_natCast_mul_prod_inv_eq_one hs hpos_hs
  have hP_le : P ≤ (H : ℝ) ^ m := by
    rw [← hlen]
    exact prod_natCast_le_pow hs H hmem
  have hP_pos : 0 < P := by
    by_contra hnp
    have hP0 : P = 0 := le_antisymm (not_lt.mp hnp) (list_map_natCast_prod_nonneg hs)
    rw [hP0, zero_mul] at hPPinv
    norm_num at hPPinv
  let lam : ℝ := (T / (2 * Real.pi)) * (P * ((Nat.factorial m : ℕ) : ℝ) / (2 * (N : ℝ)) ^ (m + 1))
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hU_bound : (T / (2 * Real.pi)) * (P * ((Nat.factorial m : ℕ) : ℝ) / (N : ℝ) ^ (m + 1)) ≤ 1 / 2 := by
    have hpi_gt : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    calc (T / (2 * Real.pi)) * (P * ((Nat.factorial m : ℕ) : ℝ) / (N : ℝ) ^ (m + 1))
        ≤ (T / (2 * Real.pi)) * ((H : ℝ) ^ m * ((Nat.factorial m : ℕ) : ℝ) / (N : ℝ) ^ (m + 1)) := by
          gcongr
      _ ≤ (T / (2 * Real.pi)) *
            (((2 / ((Nat.factorial m : ℕ) : ℝ)) * (N : ℝ) ^ (m + 1) / T) *
              ((Nat.factorial m : ℕ) : ℝ) / (N : ℝ) ^ (m + 1)) := by
          gcongr
      _ = 1 / Real.pi := by
          field_simp [Real.pi_pos.ne', hT.ne', hfac_pos.ne', hN_pos.ne']
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]
          linarith
  have hlam_le_U : lam ≤ (T / (2 * Real.pi)) * (P * ((Nat.factorial m : ℕ) : ℝ) / (N : ℝ) ^ (m + 1)) := by
    dsimp [lam]
    have hN_le_2N : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith
    gcongr
  have hlam1 : lam ≤ 1 / 2 := hlam_le_U.trans hU_bound
  have hinv_lam_le : 1 / lam ≤ 32 * ((N : ℝ) ^ (m + 1) / T) * Pinv := by
    have hinv_eq : 1 / lam =
        (2 * Real.pi * (2 : ℝ) ^ (m + 1) / ((Nat.factorial m : ℕ) : ℝ)) *
          ((N : ℝ) ^ (m + 1) / T) * Pinv := by
      dsimp [lam]
      have hPinv_eq : Pinv = 1 / P := by
        rw [eq_div_iff hP_pos.ne', mul_comm]
        exact hPPinv
      rw [hPinv_eq, mul_pow]
      field_simp [Real.pi_pos.ne', hT.ne', hP_pos.ne', hfac_pos.ne', hN_pos.ne']
    rw [hinv_eq]
    have hconst32 : 2 * Real.pi * (2 : ℝ) ^ (m + 1) / ((Nat.factorial m : ℕ) : ℝ) ≤ 32 := by
      rw [div_le_iff₀ hfac_pos]
      have h2f := two_pow_le_two_mul_factorial m
      have hpow : (2 : ℝ) ^ (m + 1) ≤ 4 * ((Nat.factorial m : ℕ) : ℝ) := by
        rw [pow_succ']
        linarith
      have h2pi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      calc 2 * Real.pi * (2 : ℝ) ^ (m + 1)
          ≤ 8 * (4 * ((Nat.factorial m : ℕ) : ℝ)) :=
            mul_le_mul h2pi hpow (by positivity) (by norm_num)
        _ = 32 * ((Nat.factorial m : ℕ) : ℝ) := by ring
    have hPinv_nn : 0 ≤ Pinv := by
      have : P * Pinv = 1 := hPPinv
      nlinarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst32 (by positivity)) hPinv_nn
  set b' : ℕ := b - hs.sum
  by_cases hb'_small : b' ≤ a + 1
  · have htriv : ‖∑ n ∈ Finset.Ico a b',
        expPhase ((T / (2 * Real.pi)) * iterDiffNat (fun k : ℕ => Real.log (k : ℝ)) hs n)‖ ≤ 1 := by
      by_cases hba : b' ≤ a
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
        norm_num
      · have hba1 : b' = a + 1 := by omega
        rw [hba1, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty,
          zero_add, norm_expPhase]
    have hone_le_inv : 1 ≤ 1 / lam := by
      rw [le_div_iff₀ hlam0]
      linarith
    exact (htriv.trans hone_le_inv).trans hinv_lam_le
  · have hrew_log : (∑ n ∈ Finset.Ico a b',
        expPhase ((T / (2 * Real.pi)) * iterDiffNat (fun k : ℕ => Real.log (k : ℝ)) hs n)) =
        ∑ n ∈ Finset.Ico a b',
          expPhase ((T / (2 * Real.pi)) * iterLogDiff hs (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [iterLogDiff_natCast]
    rw [hrew_log, norm_sum_expPhase_sign_pow_eq (Finset.Ico a b') m (T / (2 * Real.pi))
      (fun n => iterLogDiff hs (n : ℝ))]
    let g : ℕ → ℝ := fun n => (T / (2 * Real.pi)) * ((-1 : ℝ) ^ m * iterLogDiff hs (n : ℝ))
    have hanti : ∀ n, a ≤ n → n + 3 ≤ b' → g (n + 2) - g (n + 1) ≤ g (n + 1) - g n := by
      intro n hn1 _
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
      have hanti_real := sign_iterLogDiff_step_antitone hs hpos_hs hn_pos hn1_pos
        (by exact_mod_cast Nat.le_succ n)
      have hg1 : g (n + 1) - g n =
          (T / (2 * Real.pi)) * ((-1 : ℝ) ^ hs.length * (iterLogDiff hs ((n : ℝ) + 1) - iterLogDiff hs (n : ℝ))) := by
        dsimp [g]
        rw [hlen, Nat.cast_add, Nat.cast_one]
        ring
      have hg2 : g (n + 2) - g (n + 1) =
          (T / (2 * Real.pi)) *
            ((-1 : ℝ) ^ hs.length * (iterLogDiff hs (((n + 1 : ℕ) : ℝ) + 1) - iterLogDiff hs ((n + 1 : ℕ) : ℝ))) := by
        dsimp [g]
        have hcast2 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hlen, hcast2]
        ring
      rw [hg1, hg2]
      exact mul_le_mul_of_nonneg_left hanti_real (by positivity)
    have hbound : ∀ n, a ≤ n → n + 1 < b' → lam ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ 1 - lam := by
      intro n hn1 hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hg1 : g (n + 1) - g n =
          (T / (2 * Real.pi)) * ((-1 : ℝ) ^ hs.length * (iterLogDiff hs ((n : ℝ) + 1) - iterLogDiff hs (n : ℝ))) := by
        dsimp [g]
        rw [hlen, Nat.cast_add, Nat.cast_one]
        ring
      rw [hg1]
      obtain ⟨hL, hU⟩ := sign_iterLogDiff_step_bounds hs hpos_hs hn_pos
      rw [hlen] at hL hU ⊢
      have hn_ge_N : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans haN hn1)
      have hn_sum_le : (n : ℝ) + 1 + (hs.sum : ℝ) ≤ 2 * (N : ℝ) := by
        have hnat : n + 1 + hs.sum ≤ 2 * N := by omega
        exact_mod_cast hnat
      have hnum_nn : 0 ≤ P * ((Nat.factorial m : ℕ) : ℝ) :=
        mul_nonneg (list_map_natCast_prod_nonneg hs) (Nat.cast_nonneg _)
      have hn_sum_pos : 0 < (n : ℝ) + 1 + (hs.sum : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) hs.sum]
      constructor
      · calc lam
            = (T / (2 * Real.pi)) * (P * ((Nat.factorial m : ℕ) : ℝ) / (2 * (N : ℝ)) ^ (m + 1)) := rfl
          _ ≤ (T / (2 * Real.pi)) *
                (P * ((Nat.factorial m : ℕ) : ℝ) / ((n : ℝ) + 1 + (hs.sum : ℝ)) ^ (m + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div_of_nonneg_left hnum_nn (pow_pos hn_sum_pos _)
                (pow_le_pow_left₀ hn_sum_pos.le hn_sum_le _)
          _ ≤ (T / (2 * Real.pi)) *
                ((-1 : ℝ) ^ m * (iterLogDiff hs ((n : ℝ) + 1) - iterLogDiff hs (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hL (by positivity)
      · calc (T / (2 * Real.pi)) *
              ((-1 : ℝ) ^ m * (iterLogDiff hs ((n : ℝ) + 1) - iterLogDiff hs (n : ℝ)))
            ≤ (T / (2 * Real.pi)) * (P * ((Nat.factorial m : ℕ) : ℝ) / (n : ℝ) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left hU (by positivity)
          _ ≤ (T / (2 * Real.pi)) * (P * ((Nat.factorial m : ℕ) : ℝ) / (N : ℝ) ^ (m + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div_of_nonneg_left hnum_nn (pow_pos hN_pos _)
                (pow_le_pow_left₀ hN_pos.le hn_ge_N _)
          _ ≤ 1 / 2 := hU_bound
          _ ≤ 1 - lam := by linarith
    have hkl := norm_sum_exp_le_of_antitone_diff g a b' hlam0 hlam1 hanti hbound
    have hjord := two_div_sin_pi_mul_le_one_div hlam0 hlam1
    have hkl' : ‖∑ n ∈ Finset.Ico a b', expPhase (g n)‖ ≤ 1 / lam := by
      simpa [expPhase] using hkl.trans hjord
    exact hkl'.trans hinv_lam_le

/-- **`m`-th Derivative Van der Corput Dyadic Exponential Sum Bound (`van_der_corput_kth_deriv`):**
For any `m ≥ 1`, dyadic sub-interval `[a, b) ⊆ [N, 2N]` (`2 ≤ N`), frequency `T > 0`, and shift
parameter `1 ≤ H ≤ N` with `H ^ m ≤ (2 / m!) * N ^ (m + 1) / T`,
`‖∑ n ∈ Ico a b, e((T / (2π)) log n)‖ ^ (2 ^ m) ≤ 8 ^ (2 ^ m) * N ^ (2 ^ m) * (1 / H + 32 * (N ^ m / (T * H ^ m)) * (1 + log H) ^ m)`. -/
theorem van_der_corput_kth_deriv {a b N H m : ℕ} {T : ℝ}
    (hN2 : 2 ≤ N) (haN : N ≤ a) (hb2N : b ≤ 2 * N)
    (hH1 : 1 ≤ H) (hHN : H ≤ N) (hm1 : 1 ≤ m) (hT : 0 < T)
    (hH_cond : (H : ℝ) ^ m ≤ (2 / ((Nat.factorial m : ℕ) : ℝ)) * (N : ℝ) ^ (m + 1) / T) :
    ‖∑ n ∈ Finset.Ico a b, expPhase ((T / (2 * Real.pi)) * Real.log n)‖ ^ (2 ^ m) ≤
      (8 : ℝ) ^ (2 ^ m) * (N : ℝ) ^ (2 ^ m) *
        (1 / (H : ℝ) + 32 * ((N : ℝ) ^ m / (T * (H : ℝ) ^ m)) * (1 + Real.log (H : ℝ)) ^ m) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  let f : ℕ → ℝ := fun n => (T / (2 * Real.pi)) * Real.log n
  have hdiff_scale : ∀ (hs : List ℕ) (n : ℕ),
      iterDiffNat f hs n = (T / (2 * Real.pi)) * iterDiffNat (fun k : ℕ => Real.log (k : ℝ)) hs n := by
    intro hs
    induction hs with
    | nil => intro n; rfl
    | cons h hs ih =>
      intro n
      simp only [iterDiffNat, ih]
      ring
  have hweyl := weyl_iterated_bound f a b (by omega : b - a ≤ N) hH1 hHN hm1
  have hshift : shiftSum H m (fun hs =>
        ‖∑ n ∈ Finset.Ico a (b - hs.sum), expPhase (iterDiffNat f hs n)‖) ≤
      32 * ((N : ℝ) ^ (m + 1) / T) * (1 + Real.log (H : ℝ)) ^ m := by
    calc shiftSum H m (fun hs =>
          ‖∑ n ∈ Finset.Ico a (b - hs.sum), expPhase (iterDiffNat f hs n)‖)
        ≤ shiftSum H m (fun hs =>
            32 * ((N : ℝ) ^ (m + 1) / T) * (hs.map (fun h : ℕ => 1 / (h : ℝ))).prod) := by
          refine shiftSum_mono_mem H m fun hs hlen hmem => ?_
          have hrew : (∑ n ∈ Finset.Ico a (b - hs.sum), expPhase (iterDiffNat f hs n)) =
              ∑ n ∈ Finset.Ico a (b - hs.sum),
                expPhase ((T / (2 * Real.pi)) * iterDiffNat (fun k : ℕ => Real.log (k : ℝ)) hs n) := by
            refine Finset.sum_congr rfl fun n _ => by rw [hdiff_scale]
          rw [hrew]
          exact norm_sum_expPhase_iterDiffNat_log_le hN2 haN hb2N hH1 hm1 hT hH_cond hs hlen hmem
      _ = 32 * ((N : ℝ) ^ (m + 1) / T) *
            shiftSum H m (fun hs => (hs.map (fun h : ℕ => 1 / (h : ℝ))).prod) :=
          shiftSum_const_mul H m _ _
      _ = 32 * ((N : ℝ) ^ (m + 1) / T) * (∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ))) ^ m := by
          rw [shiftSum_inv_prod]
      _ ≤ 32 * ((N : ℝ) ^ (m + 1) / T) * (1 + Real.log (H : ℝ)) ^ m := by
          have hharm_nn : 0 ≤ ∑ h ∈ Finset.Ico 1 H, (1 / (h : ℝ)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          gcongr
          exact sum_Ico_one_div_le H hH1
  have hwc := weylConst_le_eight_pow m
  have hpow_ge1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hN_pow_split : (N : ℝ) ^ (2 ^ m - 1) * (N : ℝ) ^ (m + 1) = (N : ℝ) ^ (2 ^ m) * (N : ℝ) ^ m := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc ‖∑ n ∈ Finset.Ico a b, expPhase (f n)‖ ^ (2 ^ m)
      ≤ weylConst m *
          ((N : ℝ) ^ (2 ^ m) / (H : ℝ) +
            ((N : ℝ) ^ (2 ^ m - 1) / (H : ℝ) ^ m) *
              (32 * ((N : ℝ) ^ (m + 1) / T) * (1 + Real.log (H : ℝ)) ^ m)) := by
        refine hweyl.trans (mul_le_mul_of_nonneg_left ?_ (weylConst_pos m).le)
        gcongr
    _ ≤ (8 : ℝ) ^ (2 ^ m) *
          ((N : ℝ) ^ (2 ^ m) / (H : ℝ) +
            ((N : ℝ) ^ (2 ^ m - 1) / (H : ℝ) ^ m) *
              (32 * ((N : ℝ) ^ (m + 1) / T) * (1 + Real.log (H : ℝ)) ^ m)) := by
        have hlogH_nn : 0 ≤ 1 + Real.log (H : ℝ) := by
          have : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
          linarith
        exact mul_le_mul_of_nonneg_right hwc (by positivity)
    _ = (8 : ℝ) ^ (2 ^ m) * (N : ℝ) ^ (2 ^ m) *
          (1 / (H : ℝ) + 32 * ((N : ℝ) ^ m / (T * (H : ℝ) ^ m)) * (1 + Real.log (H : ℝ)) ^ m) := by
        have hrew2 : ((N : ℝ) ^ (2 ^ m - 1) / (H : ℝ) ^ m) *
              (32 * ((N : ℝ) ^ (m + 1) / T) * (1 + Real.log (H : ℝ)) ^ m) =
            (N : ℝ) ^ (2 ^ m) * (32 * ((N : ℝ) ^ m / (T * (H : ℝ) ^ m)) * (1 + Real.log (H : ℝ)) ^ m) := by
          calc ((N : ℝ) ^ (2 ^ m - 1) / (H : ℝ) ^ m) *
                (32 * ((N : ℝ) ^ (m + 1) / T) * (1 + Real.log (H : ℝ)) ^ m)
              = 32 * (((N : ℝ) ^ (2 ^ m - 1) * (N : ℝ) ^ (m + 1)) / (T * (H : ℝ) ^ m)) *
                  (1 + Real.log (H : ℝ)) ^ m := by
                field_simp [hH_pos.ne', hT.ne']
            _ = (N : ℝ) ^ (2 ^ m) *
                  (32 * ((N : ℝ) ^ m / (T * (H : ℝ) ^ m)) * (1 + Real.log (H : ℝ)) ^ m) := by
                rw [hN_pow_split]
                field_simp [hH_pos.ne', hT.ne']
        rw [hrew2]
        field_simp [hH_pos.ne']

/-- Distance parameter `η_k = 1 / (24 * (k + 1) * 2 ^ (k + 1))` for `k`-fold Weyl sub-convexity near `s.re = 1`. -/
def weylEta (k : ℕ) : ℝ :=
  1 / (24 * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1))

theorem weylEta_pos (k : ℕ) : 0 < weylEta k := by
  unfold weylEta
  positivity

theorem weylEta_le_quarter (k : ℕ) : weylEta k ≤ 1 / 4 := by
  unfold weylEta
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hden : (4 : ℝ) ≤ 24 * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1) := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hden

private lemma half_le_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  by_cases hx2 : x < 2
  · have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have h1' : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  · have hlt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    linarith

private lemma nat_factorial_le_exp_sq (m : ℕ) :
    ((Nat.factorial m : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) ^ 2) := by
  have hpow : (Nat.factorial m : ℕ) ≤ m ^ m := Nat.factorial_le_pow m
  have hpow_real : ((Nat.factorial m : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast hpow
  by_cases hm0 : m = 0
  · subst hm0; norm_num
  · have hm_le_exp : (m : ℝ) ≤ Real.exp (m : ℝ) := by
      linarith [Real.add_one_le_exp (m : ℝ)]
    calc ((Nat.factorial m : ℕ) : ℝ)
        ≤ (m : ℝ) ^ m := hpow_real
      _ ≤ (Real.exp (m : ℝ)) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_exp m
      _ = Real.exp ((m : ℝ) * (m : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_comm]
      _ = Real.exp ((m : ℝ) ^ 2) := by ring_nf

private lemma log_add_one_pow_le_rpow_quarter {k H N : ℕ}
    (hH1 : 1 ≤ H) (hHN : H ≤ N) (hN_pos : (0 : ℝ) < (N : ℝ))
    (hlogN_ge : ((k : ℝ) + 10) ^ 3 ≤ Real.log (N : ℝ)) :
    (1 + Real.log (H : ℝ)) ^ (k + 1) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hu_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity) hlogN_ge
  let v : ℝ := (Real.log (N : ℝ)) ^ (1 / 3 : ℝ)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hu_pos _
  have hv_cube : v ^ 3 = Real.log (N : ℝ) := by
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    norm_num
  have hv_ge : (k : ℝ) + 10 ≤ v := by
    calc (k : ℝ) + 10
        = (((k : ℝ) + 10) ^ 3) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((k : ℝ) + 10) 3, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ (Real.log (N : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hlogN_ge (by norm_num)
  have hlogH_le : Real.log (H : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hH_pos (by exact_mod_cast hHN)
  have h1v_cube : 1 + v ^ 3 ≤ (1 + v) ^ 3 := by
    have hdiff : (1 + v) ^ 3 - (1 + v ^ 3) = 3 * v + 3 * v ^ 2 := by ring
    have hnn : 0 ≤ 3 * v + 3 * v ^ 2 := by positivity
    linarith
  have h1u : 1 + Real.log (H : ℝ) ≤ Real.exp (3 * v) := by
    calc 1 + Real.log (H : ℝ)
        ≤ 1 + Real.log (N : ℝ) := by linarith
      _ = 1 + v ^ 3 := by rw [hv_cube]
      _ ≤ (1 + v) ^ 3 := h1v_cube
      _ ≤ (Real.exp v) ^ 3 := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp v]) 3
      _ = Real.exp (3 * v) := by
          rw [← Real.exp_nat_mul]
          norm_num
  have h3mv : 3 * (((k + 1 : ℕ) : ℝ)) * v ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hquad1 : 12 * ((k : ℝ) + 1) ≤ ((k : ℝ) + 10) ^ 2 := by
      have hdiff : ((k : ℝ) + 10) ^ 2 - 12 * ((k : ℝ) + 1) = (k : ℝ) ^ 2 + 8 * (k : ℝ) + 88 := by ring
      have hnn : 0 ≤ (k : ℝ) ^ 2 + 8 * (k : ℝ) + 88 := by positivity
      linarith
    have hquad : 12 * ((k : ℝ) + 1) ≤ v ^ 2 :=
      hquad1.trans (pow_le_pow_left₀ (by positivity) hv_ge 2)
    have hmul : (12 * ((k : ℝ) + 1)) * v ≤ v ^ 2 * v :=
      mul_le_mul_of_nonneg_right hquad hv_pos.le
    have hvc : v ^ 2 * v = Real.log (N : ℝ) := by
      calc v ^ 2 * v = v ^ 3 := by ring
        _ = Real.log (N : ℝ) := hv_cube
    rw [hvc] at hmul
    push_cast
    linarith
  have hlogH_nn : 0 ≤ 1 + Real.log (H : ℝ) := by
    have : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
    linarith
  calc (1 + Real.log (H : ℝ)) ^ (k + 1)
      ≤ (Real.exp (3 * v)) ^ (k + 1) := pow_le_pow_left₀ hlogH_nn h1u (k + 1)
    _ = Real.exp (3 * (((k + 1 : ℕ) : ℝ)) * v) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr h3mv
    _ = (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hN_pos, mul_comm]

private lemma dyadic_expPhase_log_bound {k N b : ℕ} {T : ℝ}
    (hk1 : 1 ≤ k) (hT_exp : Real.exp (((k : ℝ) + 10) ^ 4) ≤ T)
    (hN_lo : T ^ (2 / (2 * (k : ℝ) + 3)) < (N : ℝ))
    (hN_hi : (N : ℝ) ≤ T / 3) (hb2N : b ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ico N b, expPhase ((T / (2 * Real.pi)) * Real.log n)‖ ≤
      24 * (N : ℝ) ^ (1 - 6 * weylEta k) := by
  have _ := hk1
  by_cases hbN : b ≤ N
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_exp
  have hlogT_ge : ((k : ℝ) + 10) ^ 4 ≤ Real.log T := by
    rw [← Real.log_exp (((k : ℝ) + 10) ^ 4)]
    exact Real.log_le_log (Real.exp_pos _) hT_exp
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.rpow_pos_of_pos hT_pos _) hN_lo
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlogN_ge : ((k : ℝ) + 10) ^ 3 ≤ Real.log (N : ℝ) := by
    have h1 : Real.log (T ^ (2 / (2 * (k : ℝ) + 3))) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hT_pos _) hN_lo.le
    rw [Real.log_rpow hT_pos] at h1
    have hden_pos : 0 < 2 * (k : ℝ) + 3 := by positivity
    have h2 : ((k : ℝ) + 10) ^ 3 ≤ (2 / (2 * (k : ℝ) + 3)) * ((k : ℝ) + 10) ^ 4 := by
      have hsub : 2 * ((k : ℝ) + 10) ^ 4 - ((k : ℝ) + 10) ^ 3 * (2 * (k : ℝ) + 3) =
          17 * ((k : ℝ) + 10) ^ 3 := by ring
      have hnn : 0 ≤ 17 * ((k : ℝ) + 10) ^ 3 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      linarith
    have h3 : (2 / (2 * (k : ℝ) + 3)) * ((k : ℝ) + 10) ^ 4 ≤ (2 / (2 * (k : ℝ) + 3)) * Real.log T :=
      mul_le_mul_of_nonneg_left hlogT_ge (by positivity)
    linarith
  have hN2 : 2 ≤ N := by
    by_contra hlt2
    have hN_le1 : N ≤ 1 := by omega
    have hlogN_le0 : Real.log (N : ℝ) ≤ 0 :=
      Real.log_nonpos hN_pos.le (by exact_mod_cast hN_le1)
    have h1000 : (1000 : ℝ) ≤ ((k : ℝ) + 10) ^ 3 := by
      calc (1000 : ℝ) = (10 : ℝ) ^ 3 := by norm_num
        _ ≤ ((k : ℝ) + 10) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = k + 1 := ⟨k + 1, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_cast : (m : ℝ) = (k : ℝ) + 1 := by rw [hm_def]; push_cast; rfl
  have hfac_pos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) :=
    by exact_mod_cast Nat.factorial_pos m
  have hfac_le : ((Nat.factorial m : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := nat_factorial_le_exp_sq m
    have hsq_le : (m : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
      rw [hm_cast]
      have hpoly : 4 * ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 10) ^ 3 := by
        have h10 : (4 : ℝ) ≤ (k : ℝ) + 10 := by linarith
        have hsq : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 10) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        calc 4 * ((k : ℝ) + 1) ^ 2
            ≤ ((k : ℝ) + 10) * ((k : ℝ) + 10) ^ 2 :=
              mul_le_mul h10 hsq (by positivity) (by positivity)
          _ = ((k : ℝ) + 10) ^ 3 := by ring
      linarith
    calc ((Nat.factorial m : ℕ) : ℝ)
        ≤ Real.exp ((m : ℝ) ^ 2) := h1
      _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hsq_le
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]
  have hNm1_div_T : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (m + 1) / T := by
    have hexp_eq : (2 * (k : ℝ) + 3) / 2 = (m : ℝ) + 1 / 2 := by
      rw [hm_cast]; ring
    have hT_le : T ≤ (N : ℝ) ^ ((m : ℝ) + 1 / 2) := by
      have hpos_e : 0 < (2 * (k : ℝ) + 3) / 2 := by positivity
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hT_pos.le _) hN_lo.le hpos_e.le
      rw [← Real.rpow_mul hT_pos.le,
        show (2 / (2 * (k : ℝ) + 3)) * ((2 * (k : ℝ) + 3) / 2) = 1 by
          field_simp [(show (0 : ℝ) < 2 * (k : ℝ) + 3 by positivity).ne'],
        Real.rpow_one, hexp_eq] at hr
      exact hr
    rw [le_div_iff₀ hT_pos]
    calc (N : ℝ) ^ (1 / 2 : ℝ) * T
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((m : ℝ) + 1 / 2) :=
          mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = (N : ℝ) ^ ((m + 1 : ℕ) : ℝ) := by
          rw [← Real.rpow_add hN_pos]
          congr 1; push_cast; ring
      _ = (N : ℝ) ^ (m + 1) := Real.rpow_natCast (N : ℝ) (m + 1)
  obtain ⟨H_pow, hH_pow_def⟩ :
      ∃ H_pow : ℝ, H_pow = (2 / ((Nat.factorial m : ℕ) : ℝ)) * ((N : ℝ) ^ (m + 1) / T) :=
    ⟨_, rfl⟩
  have hH_pow_ge : 2 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ H_pow := by
    rw [hH_pow_def]
    have hN_half : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    calc 2 * (N : ℝ) ^ (1 / 4 : ℝ)
        = (2 / (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hN_half]
          field_simp [(Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ)).ne']
      _ ≤ (2 / ((Nat.factorial m : ℕ) : ℝ)) * ((N : ℝ) ^ (m + 1) / T) :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_two hfac_pos hfac_le)
            hNm1_div_T (by positivity) (by positivity)
  have hH_pow_pos : 0 < H_pow := lt_of_lt_of_le (by positivity) hH_pow_ge
  obtain ⟨H_real, hH_real_def⟩ : ∃ H_real : ℝ, H_real = H_pow ^ (1 / (m : ℝ)) := ⟨_, rfl⟩
  have hH_real_pow : H_real ^ m = H_pow := by
    rw [hH_real_def, ← Real.rpow_natCast, ← Real.rpow_mul hH_pow_pos.le,
      one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have hH_real_ge_N : (N : ℝ) ^ (1 / (4 * (m : ℝ))) ≤ H_real := by
    rw [hH_real_def]
    have h1 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ H_pow := by
      linarith [Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ)]
    calc (N : ℝ) ^ (1 / (4 * (m : ℝ)))
        = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / (m : ℝ)) := by
          rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
      _ ≤ H_pow ^ (1 / (m : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hH_real_ge1 : 1 ≤ H_real :=
    le_trans (Real.one_le_rpow hN_ge1 (by positivity)) hH_real_ge_N
  have hH_real_le_N : H_real ≤ (N : ℝ) := by
    have hfac_ge2 : (2 : ℝ) ≤ ((Nat.factorial m : ℕ) : ℝ) := by
      have : 2 ≤ Nat.factorial m := Nat.factorial_le hm2
      exact_mod_cast this
    have hpow_le : H_pow ≤ (N : ℝ) ^ m := by
      rw [hH_pow_def]
      have h1 : 2 / ((Nat.factorial m : ℕ) : ℝ) ≤ 1 := (div_le_one hfac_pos).mpr hfac_ge2
      have h2 : (N : ℝ) ^ (m + 1) / T ≤ (N : ℝ) ^ m := by
        rw [pow_succ, mul_div_assoc]
        have hNT : (N : ℝ) / T ≤ 1 := by
          rw [div_le_one hT_pos]; linarith
        exact mul_le_of_le_one_right (by positivity) hNT
      calc (2 / ((Nat.factorial m : ℕ) : ℝ)) * ((N : ℝ) ^ (m + 1) / T)
          ≤ 1 * (N : ℝ) ^ m := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = (N : ℝ) ^ m := one_mul _
    rw [hH_real_def]
    calc H_pow ^ (1 / (m : ℝ))
        ≤ ((N : ℝ) ^ m) ^ (1 / (m : ℝ)) :=
          Real.rpow_le_rpow hH_pow_pos.le hpow_le (by positivity)
      _ = (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
            mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  obtain ⟨H, hH_def⟩ : ∃ H : ℕ, H = ⌊H_real⌋₊ := ⟨⌊H_real⌋₊, rfl⟩
  have hH1 : 1 ≤ H := by
    rw [hH_def]
    exact Nat.le_floor (by simpa using hH_real_ge1)
  have hHN : H ≤ N := by
    rw [hH_def]
    exact Nat.floor_le_of_le hH_real_le_N
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hH_le_real : (H : ℝ) ≤ H_real := by
    rw [hH_def]
    exact Nat.floor_le (by positivity)
  have hH_cond : (H : ℝ) ^ m ≤ (2 / ((Nat.factorial m : ℕ) : ℝ)) * (N : ℝ) ^ (m + 1) / T := by
    calc (H : ℝ) ^ m ≤ H_real ^ m := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le_real m
      _ = H_pow := hH_real_pow
      _ = (2 / ((Nat.factorial m : ℕ) : ℝ)) * (N : ℝ) ^ (m + 1) / T := by
          rw [hH_pow_def]; ring
  have hH_half : H_real / 2 ≤ (H : ℝ) := by
    rw [hH_def]
    exact half_le_floor_of_one_le hH_real_ge1
  have hterm1 : 1 / (H : ℝ) ≤ 2 * (N : ℝ) ^ (-1 / (4 * (m : ℝ))) := by
    have hH_lo : (N : ℝ) ^ (1 / (4 * (m : ℝ))) / 2 ≤ (H : ℝ) :=
      le_trans (by linarith) hH_half
    calc 1 / (H : ℝ)
        ≤ 1 / ((N : ℝ) ^ (1 / (4 * (m : ℝ))) / 2) :=
          one_div_le_one_div_of_le (by positivity) hH_lo
      _ = 2 * ((N : ℝ) ^ (1 / (4 * (m : ℝ))))⁻¹ := by
          field_simp [(Real.rpow_pos_of_pos hN_pos _).ne']
      _ = 2 * (N : ℝ) ^ (-1 / (4 * (m : ℝ))) := by
          rw [← Real.rpow_neg hN_pos.le, neg_div]
  have hterm2 : 32 * ((N : ℝ) ^ m / (T * (H : ℝ) ^ m)) * (1 + Real.log (H : ℝ)) ^ m ≤
      (N : ℝ) ^ (-1 / (4 * (m : ℝ))) := by
    have hHm_ge : H_pow / (2 : ℝ) ^ m ≤ (H : ℝ) ^ m := by
      calc H_pow / (2 : ℝ) ^ m
          = (H_real / 2) ^ m := by rw [div_pow, hH_real_pow]
        _ ≤ (H : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hH_half m
    have hratio : (N : ℝ) ^ m / (T * (H : ℝ) ^ m) ≤
        ((2 : ℝ) ^ m * ((Nat.factorial m : ℕ) : ℝ) / 2) / (N : ℝ) := by
      have hTH : (2 * (N : ℝ) ^ (m + 1)) / ((2 : ℝ) ^ m * ((Nat.factorial m : ℕ) : ℝ)) ≤
          T * (H : ℝ) ^ m := by
        calc (2 * (N : ℝ) ^ (m + 1)) / ((2 : ℝ) ^ m * ((Nat.factorial m : ℕ) : ℝ))
            = T * (H_pow / (2 : ℝ) ^ m) := by
              rw [hH_pow_def]
              field_simp [hT_pos.ne', hfac_pos.ne']
          _ ≤ T * (H : ℝ) ^ m := mul_le_mul_of_nonneg_left hHm_ge hT_pos.le
      calc (N : ℝ) ^ m / (T * (H : ℝ) ^ m)
          ≤ (N : ℝ) ^ m / ((2 * (N : ℝ) ^ (m + 1)) / ((2 : ℝ) ^ m * ((Nat.factorial m : ℕ) : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hTH
        _ = ((2 : ℝ) ^ m * ((Nat.factorial m : ℕ) : ℝ) / 2) / (N : ℝ) := by
            have hNs : (N : ℝ) ^ (m + 1) = (N : ℝ) ^ m * (N : ℝ) := pow_succ (N : ℝ) m
            rw [hNs]
            field_simp [hN_pos.ne', hfac_pos.ne']
    have h32_pow : 32 * ((2 : ℝ) ^ m / 2) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow_e : 32 * ((2 : ℝ) ^ m / 2) ≤ Real.exp ((m : ℝ) + 4) := by
        have h16 : (32 : ℝ) * ((2 : ℝ) ^ m / 2) = (2 : ℝ) ^ (m + 4) := by
          have : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
          rw [this]; ring
        rw [h16]
        calc (2 : ℝ) ^ (m + 4)
            ≤ (Real.exp 1) ^ (m + 4) := pow_le_pow_left₀ zero_le_two h2_le_e (m + 4)
          _ = Real.exp ((m : ℝ) + 4) := by
              rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
      have hexp_le : (m : ℝ) + 4 ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
        rw [hm_cast]
        have hpoly : 4 * ((k : ℝ) + 5) ≤ ((k : ℝ) + 10) ^ 3 := by
          have h1 : 4 * ((k : ℝ) + 5) ≤ ((k : ℝ) + 10) ^ 2 := by
            have hd : ((k : ℝ) + 10) ^ 2 - 4 * ((k : ℝ) + 5) = (k : ℝ) ^ 2 + 16 * (k : ℝ) + 80 := by ring
            have hnn : 0 ≤ (k : ℝ) ^ 2 + 16 * (k : ℝ) + 80 := by positivity
            linarith
          have h2 : (1 : ℝ) ≤ (k : ℝ) + 10 := by linarith
          calc 4 * ((k : ℝ) + 5)
              ≤ 1 * ((k : ℝ) + 10) ^ 2 := by linarith
            _ ≤ ((k : ℝ) + 10) * ((k : ℝ) + 10) ^ 2 :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = ((k : ℝ) + 10) ^ 3 := by ring
        linarith
      calc 32 * ((2 : ℝ) ^ m / 2)
          ≤ Real.exp ((m : ℝ) + 4) := hpow_e
        _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hexp_le
        _ = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    have hlogH_pow : (1 + Real.log (H : ℝ)) ^ m ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [hm_def]
      exact log_add_one_pow_le_rpow_quarter hH1 hHN hN_pos hlogN_ge
    have hlogH_m_nn : 0 ≤ (1 + Real.log (H : ℝ)) ^ m :=
      pow_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast hH1 : (1 : ℝ) ≤ (H : ℝ))]) m
    calc 32 * ((N : ℝ) ^ m / (T * (H : ℝ) ^ m)) * (1 + Real.log (H : ℝ)) ^ m
        ≤ 32 * (((2 : ℝ) ^ m * ((Nat.factorial m : ℕ) : ℝ) / 2) / (N : ℝ)) *
            (1 + Real.log (H : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio (by norm_num)) hlogH_m_nn
      _ = ((32 * ((2 : ℝ) ^ m / 2)) * ((Nat.factorial m : ℕ) : ℝ) *
            (1 + Real.log (H : ℝ)) ^ m) / (N : ℝ) := by ring
      _ ≤ ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hN_pos.le
          exact mul_le_mul
            (mul_le_mul h32_pow hfac_le (by positivity) (by positivity))
            hlogH_pow hlogH_m_nn (by positivity)
      _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          have h34 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) =
              (N : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            norm_num
          have hN1 : (N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          rw [h34, hN1, ← Real.rpow_sub hN_pos]
          norm_num
      _ ≤ (N : ℝ) ^ (-1 / (4 * (m : ℝ))) := by
          refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          rw [neg_div, neg_le_neg_iff]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hvdc := van_der_corput_kth_deriv hN2 le_rfl hb2N hH1 hHN hm1 hT_pos hH_cond
  have hexp_eta : 1 / (4 * (m : ℝ) * (2 : ℝ) ^ m) = 6 * weylEta k := by
    rw [hm_def]
    dsimp [weylEta]
    push_cast
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2k_ne : ((2 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
    field_simp [hk1_pos.ne', h2k_ne]
    ring
  have hpow_2m : ‖∑ n ∈ Finset.Ico N b, expPhase ((T / (2 * Real.pi)) * Real.log n)‖ ^ (2 ^ m) ≤
      (24 * (N : ℝ) ^ (1 - 6 * weylEta k)) ^ (2 ^ m) := by
    calc ‖∑ n ∈ Finset.Ico N b, expPhase ((T / (2 * Real.pi)) * Real.log n)‖ ^ (2 ^ m)
        ≤ (8 : ℝ) ^ (2 ^ m) * (N : ℝ) ^ (2 ^ m) *
            (3 * (N : ℝ) ^ (-1 / (4 * (m : ℝ)))) := by
          refine hvdc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          linarith
      _ ≤ (8 : ℝ) ^ (2 ^ m) * (N : ℝ) ^ (2 ^ m) *
            ((3 : ℝ) ^ (2 ^ m) * (N : ℝ) ^ (-1 / (4 * (m : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
            _ ≤ (3 : ℝ) ^ (2 ^ m) := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
      _ = (24 : ℝ) ^ (2 ^ m) *
            ((N : ℝ) ^ (2 ^ m) * (N : ℝ) ^ (-1 / (4 * (m : ℝ)))) := by
          have h83 : (8 : ℝ) ^ (2 ^ m) * (3 : ℝ) ^ (2 ^ m) = (24 : ℝ) ^ (2 ^ m) := by
            rw [← mul_pow]; norm_num
          rw [← h83]
          ring
      _ = (24 * (N : ℝ) ^ (1 - 6 * weylEta k)) ^ (2 ^ m) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 - 6 * weylEta k)) (2 ^ m),
            ← Real.rpow_mul hN_pos.le, ← Real.rpow_natCast (N : ℝ) (2 ^ m),
            ← Real.rpow_add hN_pos]
          congr 2
          rw [← hexp_eta]
          push_cast
          have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
          field_simp [hm_pos.ne', h2m_ne]
          ring
  exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ m ≠ 0) (by positivity) hpow_2m

private lemma sum_Ico_dyadic_le (g : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ (K A B : ℕ), 1 ≤ A → B ≤ 2 ^ K * A →
      (∀ N b, A ≤ N → N < B → b ≤ B → b ≤ 2 * N → ‖∑ n ∈ Finset.Ico N b, g n‖ ≤ C) →
      ‖∑ n ∈ Finset.Ico A B, g n‖ ≤ (K : ℝ) * C := by
  intro K
  induction K with
  | zero =>
    intro A B _ hB _
    rw [pow_zero, one_mul] at hB
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
    simp
  | succ K ih =>
    intro A B hA hB hblock
    by_cases hBA : B ≤ A
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
      positivity
    have hAB : A < B := by omega
    by_cases h2A : B ≤ 2 * A
    · calc ‖∑ n ∈ Finset.Ico A B, g n‖
          ≤ C := hblock A B le_rfl hAB le_rfl h2A
        _ = 1 * C := (one_mul C).symm
        _ ≤ ((K + 1 : ℕ) : ℝ) * C :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ K + 1 by omega)) hC
    · have hsplit := Finset.sum_Ico_consecutive g (by omega : A ≤ 2 * A) (by omega : 2 * A ≤ B)
      rw [← hsplit]
      have h1 : ‖∑ n ∈ Finset.Ico A (2 * A), g n‖ ≤ C :=
        hblock A (2 * A) le_rfl hAB (by omega) le_rfl
      have hB' : B ≤ 2 ^ K * (2 * A) := by
        calc B ≤ 2 ^ (K + 1) * A := hB
          _ = 2 ^ K * (2 * A) := by rw [pow_succ]; ring
      have h2 : ‖∑ n ∈ Finset.Ico (2 * A) B, g n‖ ≤ (K : ℝ) * C :=
        ih (2 * A) B (by omega) hB' (fun N b hN1 hN2 hb1 hb2 =>
          hblock N b (by omega) hN2 hb1 hb2)
      calc ‖(∑ n ∈ Finset.Ico A (2 * A), g n) + ∑ n ∈ Finset.Ico (2 * A) B, g n‖
          ≤ ‖∑ n ∈ Finset.Ico A (2 * A), g n‖ + ‖∑ n ∈ Finset.Ico (2 * A) B, g n‖ :=
            norm_add_le _ _
        _ ≤ C + (K : ℝ) * C := add_le_add h1 h2
        _ = ((K + 1 : ℕ) : ℝ) * C := by push_cast; ring

private lemma le_two_pow_two_mul_floor_log_add_one {T : ℝ} (hT : 1 ≤ T) :
    T ≤ (2 : ℝ) ^ (2 * (⌊Real.log T⌋₊ + 1)) := by
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  have hlog_lt : Real.log T ≤ ((⌊Real.log T⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact le_of_lt (Nat.lt_floor_add_one (Real.log T))
  calc T = Real.exp (Real.log T) := (Real.exp_log hT_pos).symm
    _ ≤ Real.exp (((⌊Real.log T⌋₊ + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hlog_lt
    _ = (Real.exp (1 / 2 : ℝ)) ^ (2 * (⌊Real.log T⌋₊ + 1)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
    _ ≤ (2 : ℝ) ^ (2 * (⌊Real.log T⌋₊ + 1)) :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_half _

/-- **Near-`1` `k`-Fold Weyl Sub-Convexity Bound on `riemannZeta` (`norm_riemannZeta_near_one_le`):**
For every `k ≥ 1`, at `η_k = weylEta k = 1 / (24 * (k + 1) * 2 ^ (k + 1))`, uniformly on the strip
`1 - η_k ≤ s.re ≤ 2` at height `|s.im| ≥ exp ((k + 10) ^ 4)`,
`‖riemannZeta s‖ ≤ |s.im| ^ (η_k / (k + 1)) * (log |s.im|) ^ 2`. -/
theorem norm_riemannZeta_near_one_le {k : ℕ} (hk : 1 ≤ k) {s : ℂ}
    (hσ_lo : 1 - weylEta k ≤ s.re) (hσ_hi : s.re ≤ 2)
    (ht : Real.exp (((k : ℝ) + 10) ^ 4) ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ |s.im| ^ (weylEta k / ((k : ℝ) + 1)) * (Real.log |s.im|) ^ 2 := by
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = |s.im| := ⟨|s.im|, rfl⟩
  rw [← hT_def] at ht ⊢
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have heta_pos : 0 < weylEta k := weylEta_pos k
  have heta_q : weylEta k ≤ 1 / 4 := weylEta_le_quarter k
  have hσ_34 : 3 / 4 ≤ s.re := by linarith
  have hk10_4 : (1000 : ℝ) ≤ ((k : ℝ) + 10) ^ 4 := by
    calc (1000 : ℝ) ≤ (11 : ℝ) ^ 4 := by norm_num
      _ ≤ ((k : ℝ) + 10) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) ht
  have hlogT_ge : (1000 : ℝ) ≤ Real.log T := by
    have h1 : ((k : ℝ) + 10) ^ 4 ≤ Real.log T := by
      rw [← Real.log_exp (((k : ℝ) + 10) ^ 4)]
      exact Real.log_le_log (Real.exp_pos _) ht
    linarith
  have hT_ge16 : 16 ≤ T := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two h2e 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (((k : ℝ) + 10) ^ 4) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ T := ht
  have hT_ge1 : 1 ≤ T := by linarith
  obtain ⟨N₀, hN₀_def⟩ : ∃ N₀ : ℕ, N₀ = ⌊T / 3⌋₊ := ⟨⌊T / 3⌋₊, rfl⟩
  have htail : ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-s)‖ ≤ 30 := by
    rw [hN₀_def, hT_def]
    exact norm_riemannZeta_sub_sum_div_three_le hσ_34 hσ_hi (by rw [← hT_def]; exact hT_ge16)
  have hIcc_eq : (∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Ico 1 (N₀ + 1), (n : ℂ) ^ (-s) := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = 2 / (2 * (k : ℝ) + 3) := ⟨_, rfl⟩
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  have hα_le : α ≤ 1 / ((k : ℝ) + 1) := by
    rw [hα_def, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨M₀, hM₀_def⟩ : ∃ M₀ : ℕ, M₀ = ⌊T ^ α⌋₊ := ⟨_, rfl⟩
  have hN₀_ge1 : 1 ≤ N₀ := by
    rw [hN₀_def]
    exact Nat.le_floor (by norm_num; linarith)
  have hM₀_ge1 : 1 ≤ M₀ := by
    rw [hM₀_def]
    exact Nat.le_floor (by simpa using Real.one_le_rpow hT_ge1 hα_pos.le)
  let M₁ : ℕ := min N₀ M₀
  have hM₁_ge1 : 1 ≤ M₁ := le_min hN₀_ge1 hM₀_ge1
  have hM₁_le_N₀ : M₁ ≤ N₀ := min_le_left N₀ M₀
  have hM₁_le_M₀ : M₁ ≤ M₀ := min_le_right N₀ M₀
  have hsplit := Finset.sum_Ico_consecutive (fun n : ℕ => (n : ℂ) ^ (-s))
    (by omega : 1 ≤ M₁ + 1) (by omega : M₁ + 1 ≤ N₀ + 1)
  have hprefix : ‖∑ n ∈ Finset.Ico 1 (M₁ + 1), (n : ℂ) ^ (-s)‖ ≤
      T ^ (weylEta k / ((k : ℝ) + 1)) * (1 + Real.log T) := by
    have hM₀_le_Tα : (M₀ : ℝ) ≤ T ^ α := by
      rw [hM₀_def]
      exact Nat.floor_le (by positivity)
    have hterm_le : ∀ n ∈ Finset.Ico 1 (M₁ + 1),
        ‖(n : ℂ) ^ (-s)‖ ≤ T ^ (weylEta k / ((k : ℝ) + 1)) * (1 / (n : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn2 : n < M₁ + 1 := (Finset.mem_Ico.mp hn).2
      have hn_le_M₁ : n ≤ M₁ := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hn_le_Tα : (n : ℝ) ≤ T ^ α :=
        le_trans (by exact_mod_cast (le_trans hn_le_M₁ hM₁_le_M₀)) hM₀_le_Tα
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
      calc (n : ℝ) ^ (-s.re)
          ≤ (n : ℝ) ^ (weylEta k - 1) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        _ = (n : ℝ) ^ (weylEta k) * (1 / (n : ℝ)) := by
            rw [Real.rpow_sub hn_pos, Real.rpow_one, div_eq_mul_one_div]
        _ ≤ (T ^ α) ^ (weylEta k) * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn_pos.le hn_le_Tα heta_pos.le) (by positivity)
        _ = T ^ (α * weylEta k) * (1 / (n : ℝ)) := by
            rw [← Real.rpow_mul hT_pos.le]
        _ ≤ T ^ (weylEta k / ((k : ℝ) + 1)) * (1 / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hT_ge1 ?_) (by positivity)
            calc α * weylEta k
                ≤ (1 / ((k : ℝ) + 1)) * weylEta k :=
                  mul_le_mul_of_nonneg_right hα_le heta_pos.le
              _ = weylEta k / ((k : ℝ) + 1) := by ring
    have hM₁_add_le_T : ((M₁ + 1 : ℕ) : ℝ) ≤ T := by
      have hN₀_le : (N₀ : ℝ) ≤ T / 3 := by
        rw [hN₀_def]
        exact Nat.floor_le (by positivity)
      have h1 : (M₁ : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hM₁_le_N₀
      push_cast
      linarith
    calc ‖∑ n ∈ Finset.Ico 1 (M₁ + 1), (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Ico 1 (M₁ + 1), ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico 1 (M₁ + 1), (T ^ (weylEta k / ((k : ℝ) + 1)) * (1 / (n : ℝ))) :=
          Finset.sum_le_sum hterm_le
      _ = T ^ (weylEta k / ((k : ℝ) + 1)) * ∑ n ∈ Finset.Ico 1 (M₁ + 1), (1 / (n : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ T ^ (weylEta k / ((k : ℝ) + 1)) * (1 + Real.log ((M₁ + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ico_one_div_le (M₁ + 1) (by omega)) (by positivity)
      _ ≤ T ^ (weylEta k / ((k : ℝ) + 1)) * (1 + Real.log T) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpos : (0 : ℝ) < ((M₁ + 1 : ℕ) : ℝ) := by positivity
          linarith [Real.log_le_log hpos hM₁_add_le_T]
  have hmiddle : ‖∑ n ∈ Finset.Ico (M₁ + 1) (N₀ + 1), (n : ℂ) ^ (-s)‖ ≤
      48 * Real.log T + 48 := by
    by_cases hNM : N₀ ≤ M₀
    · have hM₁_eq : M₁ = N₀ := min_eq_left hNM
      rw [hM₁_eq, Finset.Ico_self, Finset.sum_empty, norm_zero]
      positivity
    · have hM₁_eq : M₁ = M₀ := min_eq_right (le_of_not_ge hNM)
      rw [hM₁_eq]
      let K : ℕ := 2 * (⌊Real.log T⌋₊ + 1)
      have hB_pow : N₀ + 1 ≤ 2 ^ K * (M₀ + 1) := by
        have hN₀_le : (N₀ : ℝ) ≤ T / 3 := by
          rw [hN₀_def]
          exact Nat.floor_le (by positivity)
        have hTK : T ≤ (2 : ℝ) ^ K := le_two_pow_two_mul_floor_log_add_one hT_ge1
        have hM₀1 : (1 : ℝ) ≤ ((M₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M₀ + 1 by omega)
        have hreal : ((N₀ + 1 : ℕ) : ℝ) ≤ ((2 ^ K * (M₀ + 1) : ℕ) : ℝ) := by
          calc ((N₀ + 1 : ℕ) : ℝ)
              = (N₀ : ℝ) + 1 := by push_cast; rfl
            _ ≤ T / 3 + 1 := by linarith
            _ ≤ T := by linarith
            _ ≤ (2 : ℝ) ^ K := hTK
            _ = (2 : ℝ) ^ K * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ K * ((M₀ + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hM₀1 (by positivity)
            _ = ((2 ^ K * (M₀ + 1) : ℕ) : ℝ) := by push_cast; rfl
        exact_mod_cast hreal
      have hblock : ∀ N b, M₀ + 1 ≤ N → N < N₀ + 1 → b ≤ N₀ + 1 → b ≤ 2 * N →
          ‖∑ n ∈ Finset.Ico N b, (n : ℂ) ^ (-s)‖ ≤ 24 := by
        intro N b hN_lo_nat hN_lt_B _hb_le_B hb_le_2N
        have hN1 : 1 ≤ N := by omega
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        have hN_lo : T ^ (2 / (2 * (k : ℝ) + 3)) < (N : ℝ) := by
          rw [← hα_def]
          have h1 : T ^ α < (M₀ : ℝ) + 1 := by
            rw [hM₀_def]
            exact Nat.lt_floor_add_one (T ^ α)
          have h2 : (M₀ : ℝ) + 1 ≤ (N : ℝ) := by
            have : ((M₀ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_lo_nat
            push_cast at this
            exact this
          linarith
        have hN_hi : (N : ℝ) ≤ T / 3 := by
          have hN_le_N₀ : N ≤ N₀ := by omega
          have h1 : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN_le_N₀
          have h2 : (N₀ : ℝ) ≤ T / 3 := by
            rw [hN₀_def]
            exact Nat.floor_le (by positivity)
          linarith
        have habel := norm_sum_cpow_neg_le_of_expPhase_le hN1 (s := s) (by linarith : 0 ≤ s.re)
          (b := b) (B := 24 * (N : ℝ) ^ (1 - 6 * weylEta k)) (by positivity)
          (fun m _hm1 hm2 => by
            rw [← hT_def]
            exact dyadic_expPhase_log_bound hk ht hN_lo hN_hi (le_trans hm2 hb_le_2N))
        calc ‖∑ n ∈ Finset.Ico N b, (n : ℂ) ^ (-s)‖
            ≤ (N : ℝ) ^ (-s.re) * (24 * (N : ℝ) ^ (1 - 6 * weylEta k)) := habel
          _ = 24 * ((N : ℝ) ^ (-s.re) * (N : ℝ) ^ (1 - 6 * weylEta k)) := by ring
          _ = 24 * (N : ℝ) ^ (-s.re + (1 - 6 * weylEta k)) := by
              rw [← Real.rpow_add hN_pos]
          _ ≤ 24 * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
          _ = 24 := mul_one 24
      have hdyad := sum_Ico_dyadic_le (fun n : ℕ => (n : ℂ) ^ (-s)) 24 (by norm_num)
        K (M₀ + 1) (N₀ + 1) (by omega) hB_pow hblock
      have hfl_le : (⌊Real.log T⌋₊ : ℝ) ≤ Real.log T := Nat.floor_le (by positivity)
      have hK_le : (K : ℝ) ≤ 2 * (Real.log T + 1) := by
        dsimp [K]
        push_cast
        linarith
      linarith
  have hsum_tot : ‖∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-s)‖ ≤
      T ^ (weylEta k / ((k : ℝ) + 1)) * (1 + Real.log T) + (48 * Real.log T + 48) := by
    rw [hIcc_eq, ← hsplit]
    exact (norm_add_le _ _).trans (add_le_add hprefix hmiddle)
  have hT_pow_ge1 : 1 ≤ T ^ (weylEta k / ((k : ℝ) + 1)) :=
    Real.one_le_rpow hT_ge1 (by positivity)
  have hlog_sq : 79 + 49 * Real.log T ≤ (Real.log T) ^ 2 := by
    nlinarith
  have h78_le : 1 * (78 + 48 * Real.log T) ≤
      T ^ (weylEta k / ((k : ℝ) + 1)) * (78 + 48 * Real.log T) :=
    mul_le_mul_of_nonneg_right hT_pow_ge1 (by linarith)
  calc ‖riemannZeta s‖
      ≤ ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-s)‖ +
          ‖∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-s)‖ := norm_le_norm_sub_add _ _
    _ ≤ 30 + (T ^ (weylEta k / ((k : ℝ) + 1)) * (1 + Real.log T) + (48 * Real.log T + 48)) :=
        add_le_add htail hsum_tot
    _ = T ^ (weylEta k / ((k : ℝ) + 1)) * (1 + Real.log T) + 1 * (78 + 48 * Real.log T) := by ring
    _ ≤ T ^ (weylEta k / ((k : ℝ) + 1)) * (1 + Real.log T) +
          T ^ (weylEta k / ((k : ℝ) + 1)) * (78 + 48 * Real.log T) := by
        linarith
    _ = T ^ (weylEta k / ((k : ℝ) + 1)) * (79 + 49 * Real.log T) := by ring
    _ ≤ T ^ (weylEta k / ((k : ℝ) + 1)) * (Real.log T) ^ 2 :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)

/-!
## 4. Landau's `BorelCaratheodory` Logarithmic-Derivative & Local Zero-Count Engine
-/

/-- Denominator `R ^ 2 - conj (ρ - s₀) * (z - s₀)` of the disk-`(s₀, R)` Blaschke factor at `ρ`. -/
def blaschkeDenom (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)

/-- Disk-`(s₀, R)` Blaschke factor `R * (z - ρ) / (R ^ 2 - conj (ρ - s₀) * (z - s₀))`. -/
def blaschkeFactor (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  ((R : ℂ) * (z - ρ)) / blaschkeDenom s₀ R ρ z

/-- Product of disk-`(s₀, R)` Blaschke factors over a list `zeros : List ℂ`. -/
def blaschkeProd (s₀ : ℂ) (R : ℝ) (zeros : List ℂ) (z : ℂ) : ℂ :=
  (zeros.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod

/-- Holomorphic quotient `f / B_ρ` obtained via `dslope f ρ` when `f ρ = 0`. -/
def divBlaschke (s₀ : ℂ) (R : ℝ) (f : ℂ → ℂ) (ρ z : ℂ) : ℂ :=
  dslope f ρ z * (blaschkeDenom s₀ R ρ z / (R : ℂ))

private lemma norm_blaschkeDenom_ge_quarter {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ ball s₀ (3 * R / 2)) :
    R ^ 2 / 4 ≤ ‖blaschkeDenom s₀ R ρ z‖ := by
  have hρ_le : ‖ρ - s₀‖ ≤ R / 2 := mem_closedBall_iff_norm.mp hρ
  have hz_lt : ‖z - s₀‖ < 3 * R / 2 := mem_ball_iff_norm.mp hz
  have hprod : ‖conj (ρ - s₀) * (z - s₀)‖ ≤ (3 / 4 : ℝ) * R ^ 2 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖ρ - s₀‖ * ‖z - s₀‖
        ≤ (R / 2) * (3 * R / 2) :=
          mul_le_mul hρ_le hz_lt.le (norm_nonneg _) (by positivity)
      _ = (3 / 4 : ℝ) * R ^ 2 := by ring
  have hR_sq : ‖((R : ℂ) ^ 2)‖ = R ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have htri : ‖((R : ℂ) ^ 2)‖ ≤
      ‖blaschkeDenom s₀ R ρ z‖ + ‖conj (ρ - s₀) * (z - s₀)‖ := by
    dsimp [blaschkeDenom]
    exact norm_le_norm_sub_add _ _
  linarith

private lemma blaschkeDenom_ne_zero {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ ball s₀ (3 * R / 2)) :
    blaschkeDenom s₀ R ρ z ≠ 0 := by
  have hge := norm_blaschkeDenom_ge_quarter hR hρ hz
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hge)

private lemma norm_conj_div_blaschkeDenom_le {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ closedBall s₀ (R / 2)) :
    ‖conj (ρ - s₀) / blaschkeDenom s₀ R ρ z‖ ≤ 2 / (3 * R) := by
  have hρ_le : ‖ρ - s₀‖ ≤ R / 2 := mem_closedBall_iff_norm.mp hρ
  have hz_le : ‖z - s₀‖ ≤ R / 2 := mem_closedBall_iff_norm.mp hz
  have hprod : ‖conj (ρ - s₀) * (z - s₀)‖ ≤ R ^ 2 / 4 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖ρ - s₀‖ * ‖z - s₀‖
        ≤ (R / 2) * (R / 2) := mul_le_mul hρ_le hz_le (norm_nonneg _) (by positivity)
      _ = R ^ 2 / 4 := by ring
  have hR_sq : ‖((R : ℂ) ^ 2)‖ = R ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have htri : ‖((R : ℂ) ^ 2)‖ ≤
      ‖blaschkeDenom s₀ R ρ z‖ + ‖conj (ρ - s₀) * (z - s₀)‖ := by
    dsimp [blaschkeDenom]
    exact norm_le_norm_sub_add _ _
  have hden_ge : (3 / 4 : ℝ) * R ^ 2 ≤ ‖blaschkeDenom s₀ R ρ z‖ := by linarith
  rw [norm_div, Complex.norm_conj]
  calc ‖ρ - s₀‖ / ‖blaschkeDenom s₀ R ρ z‖
      ≤ (R / 2) / ((3 / 4 : ℝ) * R ^ 2) :=
        div_le_div₀ (by positivity) hρ_le (by positivity) hden_ge
    _ = 2 / (3 * R) := by
        field_simp [hR.ne']
        ring

private lemma norm_blaschkeFactor_sphere_eq_one {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ sphere s₀ R) :
    ‖blaschkeFactor s₀ R ρ z‖ = 1 := by
  have hz_norm : ‖z - s₀‖ = R := mem_sphere_iff_norm.mp hz
  have hz_ball : z ∈ ball s₀ (3 * R / 2) := by
    rw [mem_ball_iff_norm, hz_norm]
    linarith
  have hden_ne : blaschkeDenom s₀ R ρ z ≠ 0 := blaschkeDenom_ne_zero hR hρ hz_ball
  have hmul_conj : (z - s₀) * conj (z - s₀) = (R : ℂ) ^ 2 := by
    have hw : ∀ w : ℂ, w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      intro w
      apply Complex.ext
      · simp [Complex.sq_norm, Complex.normSq_apply]
      · rw [Complex.ofReal_im]
        simp [mul_im]
        ring
    rw [hw (z - s₀), hz_norm]
    push_cast
    rfl
  have hfac : blaschkeDenom s₀ R ρ z = (z - s₀) * conj (z - ρ) := by
    dsimp [blaschkeDenom]
    rw [← hmul_conj]
    simp only [map_sub]
    ring
  have hden_norm : ‖blaschkeDenom s₀ R ρ z‖ = R * ‖z - ρ‖ := by
    rw [hfac, norm_mul, hz_norm, Complex.norm_conj]
  have hnum_norm : ‖(R : ℂ) * (z - ρ)‖ = R * ‖z - ρ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  rw [blaschkeFactor, norm_div, hnum_norm, ← hden_norm]
  exact div_self (norm_ne_zero_iff.mpr hden_ne)

private lemma norm_blaschkeFactor_center_le_half {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ρ ∈ closedBall s₀ (R / 2)) :
    ‖blaschkeFactor s₀ R ρ s₀‖ ≤ 1 / 2 := by
  have hρ_le : ‖ρ - s₀‖ ≤ R / 2 := mem_closedBall_iff_norm.mp hρ
  have hcenter : blaschkeFactor s₀ R ρ s₀ = ((R : ℂ) * (s₀ - ρ)) / ((R : ℂ) ^ 2) := by
    simp [blaschkeFactor, blaschkeDenom]
  rw [hcenter, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hR.le, norm_sub_rev]
  calc R * ‖ρ - s₀‖ / R ^ 2
      = ‖ρ - s₀‖ / R := by field_simp [hR.ne']
    _ ≤ (R / 2) / R := div_le_div_of_nonneg_right hρ_le hR.le
    _ = 1 / 2 := by field_simp [hR.ne']

private lemma mul_blaschkeFactor_divBlaschke {s₀ ρ z : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ ball s₀ (3 * R / 2))
    (hρ_zero : f ρ = 0) :
    divBlaschke s₀ R f ρ z * blaschkeFactor s₀ R ρ z = f z := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hden_ne : blaschkeDenom s₀ R ρ z ≠ 0 := blaschkeDenom_ne_zero hR hρ hz
  have hdsl : (z - ρ) * dslope f ρ z = f z := by
    have h := sub_smul_dslope f ρ z
    rw [smul_eq_mul, hρ_zero, sub_zero] at h
    exact h
  calc divBlaschke s₀ R f ρ z * blaschkeFactor s₀ R ρ z
      = (dslope f ρ z * (blaschkeDenom s₀ R ρ z / (R : ℂ))) *
          (((R : ℂ) * (z - ρ)) / blaschkeDenom s₀ R ρ z) := rfl
    _ = (z - ρ) * dslope f ρ z := by
        field_simp [hR_ne, hden_ne]
    _ = f z := hdsl

private lemma differentiableOn_divBlaschke {s₀ ρ : ℂ} {R R₁ : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hRR₁ : R < R₁) (hρ : ρ ∈ closedBall s₀ (R / 2))
    (hf : DifferentiableOn ℂ f (ball s₀ R₁)) :
    DifferentiableOn ℂ (divBlaschke s₀ R f ρ) (ball s₀ R₁) := by
  have hρ_ball : ρ ∈ ball s₀ R₁ := by
    rw [mem_ball_iff_norm]
    linarith [mem_closedBall_iff_norm.mp hρ]
  have hd_dslope : DifferentiableOn ℂ (dslope f ρ) (ball s₀ R₁) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hρ_ball)).mpr hf
  have hd_aff : Differentiable ℂ (fun z : ℂ => blaschkeDenom s₀ R ρ z / (R : ℂ)) := by
    dsimp [blaschkeDenom]
    exact (((differentiable_id.sub_const s₀).const_mul (conj (ρ - s₀))).const_sub
      ((R : ℂ) ^ 2)).div_const (R : ℂ)
  exact hd_dslope.mul hd_aff.differentiableOn

private lemma norm_closedBall_le_of_sphere_le {s₀ : ℂ} {R R₁ M : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hRR₁ : R < R₁) (hf : DifferentiableOn ℂ f (ball s₀ R₁))
    (hM : ∀ z ∈ sphere s₀ R, ‖f z‖ ≤ M) :
    ∀ z ∈ closedBall s₀ R, ‖f z‖ ≤ M := by
  have hd : DiffContOnCl ℂ f (ball s₀ R) :=
    hf.diffContOnCl_ball (closedBall_subset_ball hRR₁)
  intro z hz
  rw [← closure_ball s₀ hR.ne'] at hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ hz
  rw [frontier_ball s₀ hR.ne']
  exact hM

private lemma exists_blaschke_factorization_aux {s₀ : ℂ} {R R₁ M : ℝ}
    (hR : 0 < R) (hRR₁ : R < R₁) (hR₁ : R₁ ≤ 3 * R / 2) :
    ∀ (fuel : ℕ) {f : ℂ → ℂ},
      DifferentiableOn ℂ f (ball s₀ R₁) →
      f s₀ ≠ 0 →
      (∀ z ∈ sphere s₀ R, ‖f z‖ ≤ M) →
      M < (2 : ℝ) ^ fuel * ‖f s₀‖ →
      ∃ (zeros : List ℂ) (g : ℂ → ℂ),
        (∀ ρ ∈ zeros, ρ ∈ closedBall s₀ (R / 2)) ∧
        DifferentiableOn ℂ g (ball s₀ R₁) ∧
        (∀ z ∈ closedBall s₀ R, ‖g z‖ ≤ M) ∧
        (∀ z ∈ closedBall s₀ (R / 2), g z ≠ 0) ∧
        (2 : ℝ) ^ zeros.length * ‖f s₀‖ ≤ ‖g s₀‖ ∧
        ∀ z ∈ ball s₀ R₁, f z = g z * blaschkeProd s₀ R zeros z := by
  intro fuel
  induction fuel with
  | zero =>
    intro f hf _ hM hfuel
    have hs₀_le : ‖f s₀‖ ≤ M :=
      norm_closedBall_le_of_sphere_le hR hRR₁ hf hM s₀ (mem_closedBall_self hR.le)
    rw [pow_zero, one_mul] at hfuel
    linarith
  | succ fuel ih =>
    intro f hf hfs₀ hM hfuel
    by_cases hzero : ∃ ρ ∈ closedBall s₀ (R / 2), f ρ = 0
    · obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hzero
      let f₁ : ℂ → ℂ := divBlaschke s₀ R f ρ
      have hf₁_diff : DifferentiableOn ℂ f₁ (ball s₀ R₁) :=
        differentiableOn_divBlaschke hR hRR₁ hρ_mem hf
      have hf₁_eq : ∀ z ∈ ball s₀ R₁, f₁ z * blaschkeFactor s₀ R ρ z = f z := fun z hz =>
        mul_blaschkeFactor_divBlaschke hR hρ_mem (ball_subset_ball hR₁ hz) hρ_zero
      have hf₁_sphere : ∀ z ∈ sphere s₀ R, ‖f₁ z‖ ≤ M := by
        intro z hz
        have hz_R₁ : z ∈ ball s₀ R₁ := by
          rw [mem_ball_iff_norm, mem_sphere_iff_norm.mp hz]
          exact hRR₁
        have hmul := congrArg norm (hf₁_eq z hz_R₁)
        rw [norm_mul, norm_blaschkeFactor_sphere_eq_one hR hρ_mem hz, mul_one] at hmul
        rw [hmul]
        exact hM z hz
      have hf₁_center_ge : 2 * ‖f s₀‖ ≤ ‖f₁ s₀‖ := by
        have hs₀_R₁ : s₀ ∈ ball s₀ R₁ := mem_ball_self (lt_trans hR hRR₁)
        have hmul := congrArg norm (hf₁_eq s₀ hs₀_R₁)
        rw [norm_mul] at hmul
        have hle := mul_le_mul_of_nonneg_left
          (norm_blaschkeFactor_center_le_half hR hρ_mem) (norm_nonneg (f₁ s₀))
        linarith
      have hfs₀_pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs₀
      have hf₁_s₀_ne : f₁ s₀ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hfuel₁ : M < (2 : ℝ) ^ fuel * ‖f₁ s₀‖ := by
        calc M < (2 : ℝ) ^ (fuel + 1) * ‖f s₀‖ := hfuel
          _ = (2 : ℝ) ^ fuel * (2 * ‖f s₀‖) := by rw [pow_succ]; ring
          _ ≤ (2 : ℝ) ^ fuel * ‖f₁ s₀‖ :=
              mul_le_mul_of_nonneg_left hf₁_center_ge (by positivity)
      obtain ⟨zeros', g, hmem', hg_diff, hg_bound, hg_ne, hg_center, hfac'⟩ :=
        ih hf₁_diff hf₁_s₀_ne hf₁_sphere hfuel₁
      refine ⟨ρ :: zeros', g, ?_, hg_diff, hg_bound, hg_ne, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hρ_mem
        · exact hmem' w hw'
      · simp only [List.length_cons, pow_succ]
        calc (2 : ℝ) ^ zeros'.length * 2 * ‖f s₀‖
            = (2 : ℝ) ^ zeros'.length * (2 * ‖f s₀‖) := by ring
          _ ≤ (2 : ℝ) ^ zeros'.length * ‖f₁ s₀‖ :=
              mul_le_mul_of_nonneg_left hf₁_center_ge (by positivity)
          _ ≤ ‖g s₀‖ := hg_center
      · intro z hz
        rw [← hf₁_eq z hz, hfac' z hz]
        simp only [blaschkeProd, List.map_cons, List.prod_cons]
        ring
    · have hno : ∀ z ∈ closedBall s₀ (R / 2), f z ≠ 0 :=
        fun z hz hfz => hzero ⟨z, hz, hfz⟩
      refine ⟨[], f, by simp, hf, norm_closedBall_le_of_sphere_le hR hRR₁ hf hM,
        hno, by simp, fun z _ => by simp [blaschkeProd]⟩

private lemma exists_blaschke_factorization {s₀ : ℂ} {R R' M : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hRR' : R < R') (hf : DifferentiableOn ℂ f (ball s₀ R'))
    (hfs₀ : f s₀ ≠ 0) (hM : ∀ z ∈ sphere s₀ R, ‖f z‖ ≤ M) :
    let R₁ := min R' (3 * R / 2)
    ∃ (zeros : List ℂ) (g : ℂ → ℂ),
      (∀ ρ ∈ zeros, ρ ∈ closedBall s₀ (R / 2)) ∧
      DifferentiableOn ℂ g (ball s₀ R₁) ∧
      (∀ z ∈ closedBall s₀ R, ‖g z‖ ≤ M) ∧
      (∀ z ∈ closedBall s₀ (R / 2), g z ≠ 0) ∧
      (2 : ℝ) ^ zeros.length * ‖f s₀‖ ≤ ‖g s₀‖ ∧
      ∀ z ∈ ball s₀ R₁, f z = g z * blaschkeProd s₀ R zeros z := by
  dsimp only
  set R₁ : ℝ := min R' (3 * R / 2)
  have hRR₁ : R < R₁ := lt_min hRR' (by linarith)
  have hR₁_le : R₁ ≤ 3 * R / 2 := min_le_right _ _
  have hR₁_le_R' : R₁ ≤ R' := min_le_left _ _
  have hfs₀_pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs₀
  let fuel : ℕ := ⌊M / ‖f s₀‖⌋₊ + 1
  have hfuel : M < (2 : ℝ) ^ fuel * ‖f s₀‖ := by
    have h1 : M / ‖f s₀‖ < (fuel : ℝ) := by
      dsimp [fuel]
      push_cast
      exact Nat.lt_floor_add_one (M / ‖f s₀‖)
    have h2 : (fuel : ℝ) ≤ (2 : ℝ) ^ fuel := by
      exact_mod_cast (Nat.lt_two_pow_self (n := fuel)).le
    exact (div_lt_iff₀ hfs₀_pos).mp (lt_of_lt_of_le h1 h2)
  exact exists_blaschke_factorization_aux hR hRR₁ hR₁_le fuel
    (hf.mono (ball_subset_ball hR₁_le_R')) hfs₀ hM hfuel

private lemma norm_logDeriv_nonvanishing_le {s₀ : ℂ} {R R₁ M : ℝ} {g : ℂ → ℂ}
    (hR : 0 < R) (hRR₁ : R < R₁)
    (hg : DifferentiableOn ℂ g (ball s₀ R₁))
    (hg_bound : ∀ z ∈ closedBall s₀ R, ‖g z‖ ≤ M)
    (hg_ne : ∀ z ∈ closedBall s₀ (R / 2), g z ≠ 0) :
    ∀ z ∈ closedBall s₀ (R / 4),
      ‖logDeriv g z‖ ≤ (48 / R) * (Real.log (M / ‖g s₀‖) + 1) := by
  have hs₀_half : s₀ ∈ ball s₀ (R / 2) := mem_ball_self (by positivity)
  have hg_s₀_ne : g s₀ ≠ 0 := hg_ne s₀ (ball_subset_closedBall hs₀_half)
  have hg_s₀_pos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg_s₀_ne
  have hg_s₀_le : ‖g s₀‖ ≤ M := hg_bound s₀ (mem_closedBall_self hR.le)
  have hM_pos : 0 < M := lt_of_lt_of_le hg_s₀_pos hg_s₀_le
  have hlog_nn : 0 ≤ Real.log (M / ‖g s₀‖) :=
    Real.log_nonneg ((one_le_div hg_s₀_pos).mpr hg_s₀_le)
  let B : ℝ := Real.log (M / ‖g s₀‖) + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hsub_R₁ : ball s₀ (R / 2) ⊆ ball s₀ R₁ := ball_subset_ball (by linarith)
  have h_ld_diff : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ (R / 2)) :=
    ((hg.deriv isOpen_ball).mono hsub_R₁).div (hg.mono hsub_R₁)
      (fun z hz => hg_ne z (ball_subset_closedBall hz))
  obtain ⟨H, hH0, hH_deriv⟩ :=
    (DifferentiableOn.isExactOn_ball h_ld_diff).with_val_at s₀ 0
  have hH_diff : DifferentiableOn ℂ H (ball s₀ (R / 2)) := fun z hz =>
    (hH_deriv z hz).differentiableAt.differentiableWithinAt
  -- Show g z = g s₀ * exp (H z) on ball s₀ (R / 2)
  let φ : ℂ → ℂ := fun z => g z * Complex.exp (-H z)
  have hφ_has : ∀ z ∈ ball s₀ (R / 2), HasDerivAt φ 0 z := by
    intro z hz
    have hgz_at : DifferentiableAt ℂ g z :=
      hg.differentiableAt (isOpen_ball.mem_nhds (hsub_R₁ hz))
    have h1 : HasDerivAt g (deriv g z) z := hgz_at.hasDerivAt
    have h2 : HasDerivAt (fun w => Complex.exp (-H w))
        (Complex.exp (-H z) * -(deriv g z / g z)) z :=
      (hH_deriv z hz).neg.cexp
    have h3 := h1.mul h2
    convert h3 using 1
    have hzne : g z ≠ 0 := hg_ne z (ball_subset_closedBall hz)
    field_simp [hzne]
    ring
  have hφ_diff : DifferentiableOn ℂ φ (ball s₀ (R / 2)) := fun z hz =>
    (hφ_has z hz).differentiableAt.differentiableWithinAt
  have hH_re_le : ∀ z ∈ ball s₀ (R / 2), (H z).re ≤ B := by
    intro z hz
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball s₀ (R / 2)).isPreconnected hφ_diff
      (fun w hw => (hφ_has w hw).deriv) hz hs₀_half
    have hφ_s₀ : φ s₀ = g s₀ := by
      dsimp [φ]
      rw [hH0, neg_zero, Complex.exp_zero, mul_one]
    have hgz_eq : g z = g s₀ * Complex.exp (H z) := by
      calc g z = g z * (Complex.exp (-H z) * Complex.exp (H z)) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = φ z * Complex.exp (H z) := by dsimp [φ]; ring
        _ = g s₀ * Complex.exp (H z) := by rw [hconst, hφ_s₀]
    have hnorm_eq : ‖g z‖ = ‖g s₀‖ * Real.exp (H z).re := by
      rw [hgz_eq, norm_mul, Complex.norm_exp]
    have hgz_le_M : ‖g z‖ ≤ M :=
      hg_bound z (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
    have hexp_le : Real.exp (H z).re ≤ M / ‖g s₀‖ := by
      rw [le_div_iff₀ hg_s₀_pos, mul_comm]
      linarith
    have hre_le : (H z).re ≤ Real.log (M / ‖g s₀‖) := by
      rw [← Real.log_exp (H z).re]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    dsimp [B]
    linarith
  -- Borel-Carathéodory on ball s₀ (R / 2) evaluated on closedBall s₀ (3 * R / 8)
  have hH_norm_38 : ∀ u ∈ closedBall s₀ (3 * R / 8), ‖H u‖ ≤ 6 * B := by
    intro u hu
    let F : ℂ → ℂ := fun w => H (s₀ + w)
    have hmap_ball : ∀ w ∈ ball (0 : ℂ) (R / 2), s₀ + w ∈ ball s₀ (R / 2) := by
      intro w hw
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.mp hw
    have hF_diff : DifferentiableOn ℂ F (ball 0 (R / 2)) :=
      hH_diff.comp (differentiable_id.const_add s₀).differentiableOn hmap_ball
    have hF_re : Set.MapsTo F (ball 0 (R / 2)) {z : ℂ | z.re ≤ B} := fun w hw =>
      hH_re_le (s₀ + w) (hmap_ball w hw)
    have hF0 : F 0 = 0 := by dsimp [F]; rw [add_zero, hH0]
    let w : ℂ := u - s₀
    have hw_le : ‖w‖ ≤ 3 * R / 8 := mem_closedBall_iff_norm.mp hu
    have hw_ball : w ∈ ball (0 : ℂ) (R / 2) := by
      rw [mem_ball_zero_iff]
      linarith
    have hbc := Complex.borelCaratheodory_zero hB_pos hF_diff hF_re (by positivity) hw_ball hF0
    have hFw : F w = H u := by dsimp [F, w]; congr 1; ring
    rw [hFw] at hbc
    have hden_ge : R / 8 ≤ R / 2 - ‖w‖ := by linarith
    calc ‖H u‖
        ≤ 2 * B * ‖w‖ / (R / 2 - ‖w‖) := hbc
      _ ≤ (2 * B * (3 * R / 8)) / (R / 8) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hw_le (by positivity))
            (by positivity) hden_ge
      _ = 6 * B := by
          field_simp [hR.ne']
          ring
  -- Cauchy derivative bound on ball z (R / 8) for z ∈ closedBall s₀ (R / 4)
  intro z hz
  have hz_le : ‖z - s₀‖ ≤ R / 4 := mem_closedBall_iff_norm.mp hz
  have hsub_38 : closedBall z (R / 8) ⊆ closedBall s₀ (3 * R / 8) := by
    intro u hu
    rw [mem_closedBall_iff_norm] at hu ⊢
    calc ‖u - s₀‖ = ‖(u - z) + (z - s₀)‖ := by congr 1; ring
      _ ≤ ‖u - z‖ + ‖z - s₀‖ := norm_add_le _ _
      _ ≤ R / 8 + R / 4 := add_le_add hu hz_le
      _ = 3 * R / 8 := by ring
  have hsub_half : closedBall z (R / 8) ⊆ ball s₀ (R / 2) := fun u hu => by
    rw [mem_ball_iff_norm]
    linarith [mem_closedBall_iff_norm.mp (hsub_38 hu)]
  have hd_z : DiffContOnCl ℂ H (ball z (R / 8)) :=
    hH_diff.diffContOnCl_ball hsub_half
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by positivity : 0 < R / 8) hd_z
    (fun u hu => hH_norm_38 u (hsub_38 (sphere_subset_closedBall hu)))
  have hz_half : z ∈ ball s₀ (R / 2) :=
    hsub_half (mem_closedBall_self (by positivity))
  have hderiv_eq : deriv H z = logDeriv g z := by
    rw [(hH_deriv z hz_half).deriv, logDeriv_apply]
  rw [← hderiv_eq]
  calc ‖deriv H z‖
      ≤ (6 * B) / (R / 8) := hcauchy
    _ = (48 / R) * B := by field_simp [hR.ne']; ring

private lemma hasDerivAt_blaschkeFactor {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ ball s₀ (3 * R / 2)) :
    HasDerivAt (blaschkeFactor s₀ R ρ)
      (((R : ℂ) * blaschkeDenom s₀ R ρ z +
          ((R : ℂ) * (z - ρ)) * conj (ρ - s₀)) /
        (blaschkeDenom s₀ R ρ z) ^ 2) z := by
  have hden_ne : blaschkeDenom s₀ R ρ z ≠ 0 := blaschkeDenom_ne_zero hR hρ hz
  have hu : HasDerivAt (fun w : ℂ => (R : ℂ) * (w - ρ)) (R : ℂ) z := by
    have h1 := ((hasDerivAt_id z).sub_const ρ).const_mul (R : ℂ)
    rw [mul_one] at h1
    exact h1
  have hv : HasDerivAt (blaschkeDenom s₀ R ρ) (-conj (ρ - s₀)) z := by
    have h1 := ((hasDerivAt_id z).sub_const s₀).const_mul (conj (ρ - s₀))
    have h2 := (hasDerivAt_const z ((R : ℂ) ^ 2)).sub h1
    convert h2 using 1
    · ext w
      rfl
    · ring
  have hq := hu.div hv hden_ne
  convert hq using 1
  · ext w
    rfl
  · ring

private lemma logDeriv_blaschkeFactor_eq {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ ball s₀ (3 * R / 2))
    (hzρ : z ≠ ρ) :
    logDeriv (blaschkeFactor s₀ R ρ) z =
      1 / (z - ρ) + conj (ρ - s₀) / blaschkeDenom s₀ R ρ z := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hden_ne : blaschkeDenom s₀ R ρ z ≠ 0 := blaschkeDenom_ne_zero hR hρ hz
  have hsub_ne : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  rw [logDeriv_apply, (hasDerivAt_blaschkeFactor hR hρ hz).deriv, blaschkeFactor]
  field_simp [hR_ne, hden_ne, hsub_ne]

private lemma differentiableAt_blaschkeProd {s₀ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : z ∈ ball s₀ (3 * R / 2))
    (zeros : List ℂ) (hmem : ∀ ρ ∈ zeros, ρ ∈ closedBall s₀ (R / 2)) :
    DifferentiableAt ℂ (blaschkeProd s₀ R zeros) z := by
  induction zeros with
  | nil =>
    have heq : blaschkeProd s₀ R [] = fun _ => (1 : ℂ) := rfl
    rw [heq]
    exact differentiableAt_const 1
  | cons ρ zeros ih =>
    have hρ : ρ ∈ closedBall s₀ (R / 2) := hmem ρ List.mem_cons_self
    have hih := ih (fun w hw => hmem w (List.mem_cons_of_mem ρ hw))
    have heq : blaschkeProd s₀ R (ρ :: zeros) =
        fun w => blaschkeFactor s₀ R ρ w * blaschkeProd s₀ R zeros w := rfl
    rw [heq]
    exact (hasDerivAt_blaschkeFactor hR hρ hz).differentiableAt.mul hih

private lemma logDeriv_blaschkeProd_eq {s₀ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : z ∈ ball s₀ (3 * R / 2))
    (zeros : List ℂ) (hmem : ∀ ρ ∈ zeros, ρ ∈ closedBall s₀ (R / 2))
    (hne : blaschkeProd s₀ R zeros z ≠ 0) :
    logDeriv (blaschkeProd s₀ R zeros) z =
      (zeros.map (fun ρ => 1 / (z - ρ))).sum +
        (zeros.map (fun ρ => conj (ρ - s₀) / blaschkeDenom s₀ R ρ z)).sum := by
  induction zeros with
  | nil =>
    have heq : blaschkeProd s₀ R [] = fun _ => (1 : ℂ) := rfl
    rw [heq, logDeriv_const]
    simp
  | cons ρ zeros ih =>
    have hρ : ρ ∈ closedBall s₀ (R / 2) := hmem ρ List.mem_cons_self
    have hmem' : ∀ w ∈ zeros, w ∈ closedBall s₀ (R / 2) :=
      fun w hw => hmem w (List.mem_cons_of_mem ρ hw)
    have hmul_ne : blaschkeFactor s₀ R ρ z * blaschkeProd s₀ R zeros z ≠ 0 := hne
    have hB_ne : blaschkeFactor s₀ R ρ z ≠ 0 := left_ne_zero_of_mul hmul_ne
    have hP_ne : blaschkeProd s₀ R zeros z ≠ 0 := right_ne_zero_of_mul hmul_ne
    have hzρ : z ≠ ρ := by
      intro hEq
      apply hB_ne
      simp [blaschkeFactor, hEq]
    have heq : blaschkeProd s₀ R (ρ :: zeros) =
        fun w => blaschkeFactor s₀ R ρ w * blaschkeProd s₀ R zeros w := rfl
    rw [heq]
    have hld_mul := logDeriv_mul z hB_ne hP_ne
      (hasDerivAt_blaschkeFactor hR hρ hz).differentiableAt
      (differentiableAt_blaschkeProd hR hz zeros hmem')
    change logDeriv (blaschkeFactor s₀ R ρ * blaschkeProd s₀ R zeros) z = _
    rw [hld_mul, logDeriv_blaschkeFactor_eq hR hρ hz hzρ, ih hmem' hP_ne]
    simp only [List.map_cons, List.sum_cons]
    ring

private lemma blaschkeProd_eq_zero_iff {s₀ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : z ∈ ball s₀ (3 * R / 2))
    (zeros : List ℂ) (hmem : ∀ ρ ∈ zeros, ρ ∈ closedBall s₀ (R / 2)) :
    blaschkeProd s₀ R zeros z = 0 ↔ z ∈ zeros := by
  induction zeros with
  | nil =>
    simp [blaschkeProd]
  | cons ρ zeros ih =>
    have hρ : ρ ∈ closedBall s₀ (R / 2) := hmem ρ List.mem_cons_self
    have hmem' : ∀ w ∈ zeros, w ∈ closedBall s₀ (R / 2) :=
      fun w hw => hmem w (List.mem_cons_of_mem ρ hw)
    have hden_ne : blaschkeDenom s₀ R ρ z ≠ 0 := blaschkeDenom_ne_zero hR hρ hz
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hcons : blaschkeProd s₀ R (ρ :: zeros) z =
        blaschkeFactor s₀ R ρ z * blaschkeProd s₀ R zeros z := rfl
    rw [hcons, mul_eq_zero, ih hmem', List.mem_cons]
    refine or_congr ?_ Iff.rfl
    rw [blaschkeFactor, div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h1 | h2) | h3)
      · exact False.elim (hR_ne h1)
      · exact sub_eq_zero.mp h2
      · exact False.elim (hden_ne h3)
    · intro hEq
      exact Or.inl (Or.inr (sub_eq_zero.mpr hEq))

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_le_log (Real.exp_pos _) hexp_half

private lemma norm_list_map_sum_le {α : Type*} (l : List α) (φ : α → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x ∈ l, ‖φ x‖ ≤ C) :
    ‖(l.map φ).sum‖ ≤ (l.length : ℝ) * C := by
  induction l with
  | nil =>
    simp
  | cons x xs ih =>
    have hx : ‖φ x‖ ≤ C := h x List.mem_cons_self
    have hxs : ‖(xs.map φ).sum‖ ≤ (xs.length : ℝ) * C :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have _ := hC
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc ‖φ x + (xs.map φ).sum‖
        ≤ ‖φ x‖ + ‖(xs.map φ).sum‖ := norm_add_le _ _
      _ ≤ C + (xs.length : ℝ) * C := add_le_add hx hxs
      _ = ((xs.length : ℝ) + 1) * C := by ring

private lemma list_map_re_sum_nonneg (l : List ℂ) (φ : ℂ → ℂ)
    (h : ∀ x ∈ l, 0 ≤ (φ x).re) :
    0 ≤ ((l.map φ).sum).re := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, add_re]
    exact add_nonneg (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private lemma le_list_map_re_sum_of_mem (l : List ℂ) (φ : ℂ → ℂ) {x₀ : ℂ}
    (hx₀ : x₀ ∈ l) (h : ∀ x ∈ l, 0 ≤ (φ x).re) :
    (φ x₀).re ≤ ((l.map φ).sum).re := by
  induction l with
  | nil => simp at hx₀
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, add_re]
    rcases List.mem_cons.mp hx₀ with rfl | hmem
    · have hrest := list_map_re_sum_nonneg xs φ
        (fun y hy => h y (List.mem_cons_of_mem x₀ hy))
      linarith
    · have hx_nn : 0 ≤ (φ x).re := h x List.mem_cons_self
      have hih := ih hmem (fun y hy => h y (List.mem_cons_of_mem x hy))
      linarith

/-- **Landau's `BorelCaratheodory` Logarithmic-Derivative & Local Zero-Count Decomposition:**
If `f` is holomorphic on `ball s₀ R'` (`0 < R < R'`), `f s₀ ≠ 0`, and `‖f z‖ ≤ M` on `sphere s₀ R`,
then there exists a list `zeros : List ℂ` of the zeros of `f` in `closedBall s₀ (R / 2)` (counted
with multiplicity) such that:
1. `(zeros.length : ℝ) ≤ 2 * log (M / ‖f s₀‖)` (and `(2 : ℝ) ^ zeros.length * ‖f s₀‖ ≤ M`),
2. For all `ρ ∈ closedBall s₀ (R / 2)`, `f ρ = 0 ↔ ρ ∈ zeros` (and every `ρ ∈ zeros` lies in
   `closedBall s₀ (R / 2)`),
3. For every `z ∈ closedBall s₀ (R / 4)` with `f z ≠ 0`,
   `‖logDeriv f z - ∑ ρ ← zeros, 1 / (z - ρ)‖ ≤ (50 / R) * (log (M / ‖f s₀‖) + 1)`. -/
theorem landau_logDeriv_decomposition {s₀ : ℂ} {R R' M : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hRR' : R < R') (hf : DifferentiableOn ℂ f (ball s₀ R'))
    (hfs₀ : f s₀ ≠ 0) (hM : ∀ z ∈ sphere s₀ R, ‖f z‖ ≤ M) :
    ∃ zeros : List ℂ,
      (∀ ρ ∈ zeros, ρ ∈ closedBall s₀ (R / 2)) ∧
      (∀ ρ ∈ closedBall s₀ (R / 2), f ρ = 0 ↔ ρ ∈ zeros) ∧
      (2 : ℝ) ^ zeros.length * ‖f s₀‖ ≤ M ∧
      (zeros.length : ℝ) ≤ 2 * Real.log (M / ‖f s₀‖) ∧
      ∀ z ∈ closedBall s₀ (R / 4), f z ≠ 0 →
        ‖logDeriv f z - (zeros.map (fun ρ => 1 / (z - ρ))).sum‖ ≤
          (50 / R) * (Real.log (M / ‖f s₀‖) + 1) := by
  set R₁ : ℝ := min R' (3 * R / 2)
  have hRR₁ : R < R₁ := lt_min hRR' (by linarith)
  have hR₁_le : R₁ ≤ 3 * R / 2 := min_le_right _ _
  obtain ⟨zeros, g, hmem, hg_diff, hg_bound, hg_ne, hg_center, hfac⟩ :=
    exists_blaschke_factorization hR hRR' hf hfs₀ hM
  have hfs₀_pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs₀
  have hgs₀_le_M : ‖g s₀‖ ≤ M := hg_bound s₀ (mem_closedBall_self hR.le)
  have hpow_le_M : (2 : ℝ) ^ zeros.length * ‖f s₀‖ ≤ M := hg_center.trans hgs₀_le_M
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hpow_le_M
  have hlen_le : (zeros.length : ℝ) ≤ 2 * Real.log (M / ‖f s₀‖) := by
    have hpow_div : (2 : ℝ) ^ zeros.length ≤ M / ‖f s₀‖ :=
      (le_div_iff₀ hfs₀_pos).mpr hpow_le_M
    have hlog := Real.log_le_log (by positivity) hpow_div
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
    have hmul : (zeros.length : ℝ) * (1 / 2 : ℝ) ≤ (zeros.length : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    linarith
  have hzero_iff : ∀ ρ ∈ closedBall s₀ (R / 2), f ρ = 0 ↔ ρ ∈ zeros := by
    intro ρ hρ_cb
    have hρ_R₁ : ρ ∈ ball s₀ R₁ := by
      rw [mem_ball_iff_norm]
      linarith [mem_closedBall_iff_norm.mp hρ_cb]
    have hρ_32 : ρ ∈ ball s₀ (3 * R / 2) := ball_subset_ball hR₁_le hρ_R₁
    rw [hfac ρ hρ_R₁, mul_eq_zero]
    have hgρ_ne : g ρ ≠ 0 := hg_ne ρ hρ_cb
    simp only [hgρ_ne, false_or]
    exact blaschkeProd_eq_zero_iff hR hρ_32 zeros hmem
  refine ⟨zeros, hmem, hzero_iff, hpow_le_M, hlen_le, ?_⟩
  intro z hz hfz_ne
  have hz_R₁ : z ∈ ball s₀ R₁ := by
    rw [mem_ball_iff_norm]
    linarith [mem_closedBall_iff_norm.mp hz]
  have hz_32 : z ∈ ball s₀ (3 * R / 2) := ball_subset_ball hR₁_le hz_R₁
  have hz_half : z ∈ closedBall s₀ (R / 2) :=
    closedBall_subset_closedBall (by linarith) hz
  have hfz_prod : f z = g z * blaschkeProd s₀ R zeros z := hfac z hz_R₁
  have hprod_ne : g z * blaschkeProd s₀ R zeros z ≠ 0 := hfz_prod ▸ hfz_ne
  have hgz_ne : g z ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hPz_ne : blaschkeProd s₀ R zeros z ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hev : f =ᶠ[𝓝 z] (g * blaschkeProd s₀ R zeros) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz_R₁) (fun w hw => hfac w hw)
  have hld_eq : logDeriv f z =
      logDeriv g z + logDeriv (blaschkeProd s₀ R zeros) z := by
    rw [logDeriv_apply, hev.deriv_eq, hfz_prod, ← Pi.mul_apply, ← logDeriv_apply]
    exact logDeriv_mul z hgz_ne hPz_ne
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz_R₁))
      (differentiableAt_blaschkeProd hR hz_32 zeros hmem)
  rw [hld_eq, logDeriv_blaschkeProd_eq hR hz_32 zeros hmem hPz_ne]
  have hsub_eq :
      (logDeriv g z + ((zeros.map (fun ρ => 1 / (z - ρ))).sum +
          (zeros.map (fun ρ => conj (ρ - s₀) / blaschkeDenom s₀ R ρ z)).sum)) -
        (zeros.map (fun ρ => 1 / (z - ρ))).sum =
      logDeriv g z + (zeros.map (fun ρ => conj (ρ - s₀) / blaschkeDenom s₀ R ρ z)).sum := by
    ring
  rw [hsub_eq]
  have hg_ld_bound : ‖logDeriv g z‖ ≤ (48 / R) * (Real.log (M / ‖f s₀‖) + 1) := by
    have h1 := norm_logDeriv_nonvanishing_le hR hRR₁ hg_diff hg_bound hg_ne z hz
    have hfs₀_le_gs₀ : ‖f s₀‖ ≤ ‖g s₀‖ := by
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ zeros.length :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      calc ‖f s₀‖ = 1 * ‖f s₀‖ := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ zeros.length * ‖f s₀‖ :=
            mul_le_mul_of_nonneg_right h1pow (norm_nonneg _)
        _ ≤ ‖g s₀‖ := hg_center
    have hgs₀_pos : 0 < ‖g s₀‖ := lt_of_lt_of_le hfs₀_pos hfs₀_le_gs₀
    have hlog_mono : Real.log (M / ‖g s₀‖) ≤ Real.log (M / ‖f s₀‖) :=
      Real.log_le_log (div_pos hM_pos hgs₀_pos)
        (div_le_div_of_nonneg_left hM_pos.le hfs₀_pos hfs₀_le_gs₀)
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hrem_bound : ‖(zeros.map (fun ρ => conj (ρ - s₀) / blaschkeDenom s₀ R ρ z)).sum‖ ≤
      (2 / R) * (Real.log (M / ‖f s₀‖) + 1) := by
    have hlist := norm_list_map_sum_le zeros
      (fun ρ => conj (ρ - s₀) / blaschkeDenom s₀ R ρ z) (C := 2 / (3 * R)) (by positivity)
      (fun ρ hρ => norm_conj_div_blaschkeDenom_le hR (hmem ρ hρ) hz_half)
    have hlog_nn : 0 ≤ Real.log (M / ‖f s₀‖) := by
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ zeros.length :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hfs₀_le_M : ‖f s₀‖ ≤ M := by
        calc ‖f s₀‖ = 1 * ‖f s₀‖ := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ zeros.length * ‖f s₀‖ :=
              mul_le_mul_of_nonneg_right h1pow (norm_nonneg _)
          _ ≤ M := hpow_le_M
      exact Real.log_nonneg ((one_le_div hfs₀_pos).mpr hfs₀_le_M)
    calc ‖(zeros.map (fun ρ => conj (ρ - s₀) / blaschkeDenom s₀ R ρ z)).sum‖
        ≤ (zeros.length : ℝ) * (2 / (3 * R)) := hlist
      _ ≤ (2 * Real.log (M / ‖f s₀‖)) * (2 / (3 * R)) :=
          mul_le_mul_of_nonneg_right hlen_le (by positivity)
      _ = (4 / (3 * R)) * Real.log (M / ‖f s₀‖) := by ring
      _ ≤ (2 / R) * (Real.log (M / ‖f s₀‖) + 1) := by
          have h1 : 4 / (3 * R) ≤ 2 / R := by
            rw [div_le_div_iff₀ (by positivity) hR]
            linarith
          calc (4 / (3 * R)) * Real.log (M / ‖f s₀‖)
              ≤ (2 / R) * Real.log (M / ‖f s₀‖) :=
                mul_le_mul_of_nonneg_right h1 hlog_nn
            _ ≤ (2 / R) * (Real.log (M / ‖f s₀‖) + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ‖logDeriv g z + (zeros.map (fun ρ => conj (ρ - s₀) / blaschkeDenom s₀ R ρ z)).sum‖
      ≤ ‖logDeriv g z‖ + ‖(zeros.map (fun ρ => conj (ρ - s₀) / blaschkeDenom s₀ R ρ z)).sum‖ :=
        norm_add_le _ _
    _ ≤ (48 / R) * (Real.log (M / ‖f s₀‖) + 1) + (2 / R) * (Real.log (M / ‖f s₀‖) + 1) :=
        add_le_add hg_ld_bound hrem_bound
    _ = (50 / R) * (Real.log (M / ‖f s₀‖) + 1) := by ring

/-- **Landau Zero-Distance Bound on `‖logDeriv f z‖` (`landau_norm_logDeriv_le_of_dist_zeros`):**
If `f` is holomorphic on `ball s₀ R'` (`0 < R < R'`), `f s₀ ≠ 0`, `‖f‖ ≤ M` on `sphere s₀ R`, and
`z ∈ closedBall s₀ (R / 4)` satisfies `d ≤ ‖z - ρ‖` (`0 < d`) for every zero `ρ` of `f` in
`closedBall s₀ (R / 2)`, then `‖logDeriv f z‖ ≤ (2 / d + 50 / R) * (log (M / ‖f s₀‖) + 1)`. -/
theorem landau_norm_logDeriv_le_of_dist_zeros {s₀ z : ℂ} {R R' M d : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hRR' : R < R') (hf : DifferentiableOn ℂ f (ball s₀ R'))
    (hfs₀ : f s₀ ≠ 0) (hM : ∀ w ∈ sphere s₀ R, ‖f w‖ ≤ M)
    (hz : z ∈ closedBall s₀ (R / 4)) (hd : 0 < d)
    (hdist : ∀ ρ ∈ closedBall s₀ (R / 2), f ρ = 0 → d ≤ ‖z - ρ‖) :
    ‖logDeriv f z‖ ≤ (2 / d + 50 / R) * (Real.log (M / ‖f s₀‖) + 1) := by
  obtain ⟨zeros, hmem, hzero_iff, hpow_le_M, hlen_le, hdecomp⟩ :=
    landau_logDeriv_decomposition hR hRR' hf hfs₀ hM
  have hfz_ne : f z ≠ 0 := by
    intro hfz0
    have hz_half : z ∈ closedBall s₀ (R / 2) :=
      closedBall_subset_closedBall (by linarith) hz
    have h0 := hdist z hz_half hfz0
    rw [sub_self, norm_zero] at h0
    linarith
  have hmain := hdecomp z hz hfz_ne
  have hpoles : ‖(zeros.map (fun ρ => 1 / (z - ρ))).sum‖ ≤
      (2 / d) * (Real.log (M / ‖f s₀‖) + 1) := by
    have hlist := norm_list_map_sum_le zeros (fun ρ => 1 / (z - ρ)) (C := 1 / d) (by positivity)
      (fun ρ hρ => by
        have hρ_cb := hmem ρ hρ
        have hρ_zero := (hzero_iff ρ hρ_cb).mpr hρ
        rw [norm_div, norm_one]
        exact one_div_le_one_div_of_le hd (hdist ρ hρ_cb hρ_zero))
    have hfs₀_pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs₀
    have hlog_nn : 0 ≤ Real.log (M / ‖f s₀‖) := by
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ zeros.length :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hfs₀_le_M : ‖f s₀‖ ≤ M := by
        calc ‖f s₀‖ = 1 * ‖f s₀‖ := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ zeros.length * ‖f s₀‖ :=
              mul_le_mul_of_nonneg_right h1pow (norm_nonneg _)
          _ ≤ M := hpow_le_M
      exact Real.log_nonneg ((one_le_div hfs₀_pos).mpr hfs₀_le_M)
    calc ‖(zeros.map (fun ρ => 1 / (z - ρ))).sum‖
        ≤ (zeros.length : ℝ) * (1 / d) := hlist
      _ ≤ (2 * Real.log (M / ‖f s₀‖)) * (1 / d) :=
          mul_le_mul_of_nonneg_right hlen_le (by positivity)
      _ = (2 / d) * Real.log (M / ‖f s₀‖) := by ring
      _ ≤ (2 / d) * (Real.log (M / ‖f s₀‖) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ‖logDeriv f z‖
      ≤ ‖logDeriv f z - (zeros.map (fun ρ => 1 / (z - ρ))).sum‖ +
          ‖(zeros.map (fun ρ => 1 / (z - ρ))).sum‖ := norm_le_norm_sub_add _ _
    _ ≤ (50 / R) * (Real.log (M / ‖f s₀‖) + 1) +
          (2 / d) * (Real.log (M / ‖f s₀‖) + 1) := add_le_add hmain hpoles
    _ = (2 / d + 50 / R) * (Real.log (M / ‖f s₀‖) + 1) := by ring

/-- **Landau's Real-Part Logarithmic-Derivative Inequality at `s₀` (`landau_neg_re_logDeriv_center_le`):**
If `f` is holomorphic on `ball s₀ R'` (`0 < R < R'`), `f s₀ ≠ 0`, `‖f‖ ≤ M` on `sphere s₀ R`, and
every zero `ρ ∈ closedBall s₀ (R / 2)` of `f` satisfies `ρ.re ≤ s₀.re`, then:
1. `(-logDeriv f s₀).re ≤ (50 / R) * (log (M / ‖f s₀‖) + 1)`, and
2. For any zero `ρ₀ ∈ closedBall s₀ (R / 2)` of `f`,
   `(-logDeriv f s₀).re ≤ -((1 / (s₀ - ρ₀)).re) + (50 / R) * (log (M / ‖f s₀‖) + 1)`. -/
theorem landau_neg_re_logDeriv_center_le {s₀ : ℂ} {R R' M : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hRR' : R < R') (hf : DifferentiableOn ℂ f (ball s₀ R'))
    (hfs₀ : f s₀ ≠ 0) (hM : ∀ w ∈ sphere s₀ R, ‖f w‖ ≤ M)
    (hre_zeros : ∀ ρ ∈ closedBall s₀ (R / 2), f ρ = 0 → ρ.re ≤ s₀.re) :
    ((-logDeriv f s₀).re ≤ (50 / R) * (Real.log (M / ‖f s₀‖) + 1)) ∧
      (∀ ρ₀ ∈ closedBall s₀ (R / 2), f ρ₀ = 0 →
        (-logDeriv f s₀).re ≤
          -((1 / (s₀ - ρ₀)).re) + (50 / R) * (Real.log (M / ‖f s₀‖) + 1)) := by
  obtain ⟨zeros, hmem, hzero_iff, _, _, hdecomp⟩ :=
    landau_logDeriv_decomposition hR hRR' hf hfs₀ hM
  have hs₀_q : s₀ ∈ closedBall s₀ (R / 4) := mem_closedBall_self (by positivity)
  have hmain := hdecomp s₀ hs₀_q hfs₀
  have hre_diff : (-logDeriv f s₀).re + ((zeros.map (fun ρ => 1 / (s₀ - ρ))).sum).re ≤
      (50 / R) * (Real.log (M / ‖f s₀‖) + 1) := by
    have h1 : (-(logDeriv f s₀ - (zeros.map (fun ρ => 1 / (s₀ - ρ))).sum)).re ≤
        ‖-(logDeriv f s₀ - (zeros.map (fun ρ => 1 / (s₀ - ρ))).sum)‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [norm_neg] at h1
    have h2 : (-(logDeriv f s₀ - (zeros.map (fun ρ => 1 / (s₀ - ρ))).sum)).re =
        (-logDeriv f s₀).re + ((zeros.map (fun ρ => 1 / (s₀ - ρ))).sum).re := by
      simp only [neg_sub, sub_re, neg_re]
      ring
    linarith
  have hterm_nn : ∀ ρ ∈ zeros, 0 ≤ (1 / (s₀ - ρ)).re := by
    intro ρ hρ
    have hρ_cb := hmem ρ hρ
    have hρ_re : ρ.re ≤ s₀.re := hre_zeros ρ hρ_cb ((hzero_iff ρ hρ_cb).mpr hρ)
    rw [one_div, Complex.inv_re, sub_re]
    exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
  constructor
  · have hsum_nn := list_map_re_sum_nonneg zeros (fun ρ => 1 / (s₀ - ρ)) hterm_nn
    linarith
  · intro ρ₀ hρ₀_cb hρ₀_zero
    have hρ₀_mem : ρ₀ ∈ zeros := (hzero_iff ρ₀ hρ₀_cb).mp hρ₀_zero
    have hle := le_list_map_re_sum_of_mem zeros (fun ρ => 1 / (s₀ - ρ)) hρ₀_mem hterm_nn
    linarith

/-!
## 5. `ζ' / ζ` Bounds & Littlewood's `(log log |t|) / log |t|` Zero-Free Region
-/

/-- Uniform upper bound `‖riemannZeta s‖ ≤ 2 + 1 / (s.re - 1)` on the right half-plane `1 < s.re`. -/
theorem norm_riemannZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 2 + 1 / (s.re - 1) := by
  set x : ℝ := s.re
  have hx1 : 1 < x := hs
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hterm_norm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ = 1 / ((n : ℝ) + 1) ^ x := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, norm_one, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  have hsum_real : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ x) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ x) :=
      Real.summable_one_div_nat_rpow.mpr hx1
    have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ x) :=
      (summable_nat_add_iff 1).mpr h1
    exact h2.congr fun n => by push_cast; rfl
  have hsum_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
    simp_rw [hterm_norm]
    exact hsum_real
  have hle_tsum : ‖riemannZeta s‖ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ x := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    calc ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ x := tsum_congr hterm_norm
  have htsum_eq : (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ x) = ‖riemannZeta (x : ℂ)‖ := by
    have hzeta_x := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (x : ℂ)) (by simpa using hx1)
    have hterm_x : ∀ n : ℕ,
        (1 : ℂ) / ((n : ℂ) + 1) ^ (x : ℂ) = ((1 / ((n : ℝ) + 1) ^ x : ℝ) : ℂ) := by
      intro n
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_cpow hn_nn]
      push_cast
      rfl
    have htsum_nn : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ x :=
      tsum_nonneg fun _ => by positivity
    rw [hzeta_x, tsum_congr hterm_x, ← Complex.ofReal_tsum, Complex.norm_real,
      Real.norm_of_nonneg htsum_nn]
  have hnorm_x : ‖riemannZeta (x : ℂ)‖ ≤ 2 + 1 / (x - 1) := by
    have hx_ne1 : (x : ℂ) ≠ 1 := by
      intro h
      have : x = 1 := Complex.ofReal_inj.mp h
      linarith
    have hEM := norm_riemannZeta_sub_sum_le (N := 1) le_rfl (s := (x : ℂ))
      (by simpa using hx0) hx_ne1
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
      Real.one_rpow, Complex.ofReal_re] at hEM
    have hnorm_sub : ‖(x : ℂ) - 1‖ = x - 1 := by
      have : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hnorm_x0 : ‖(x : ℂ)‖ = x := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    rw [hnorm_sub, hnorm_x0, mul_one, div_self hx0.ne'] at hEM
    calc ‖riemannZeta (x : ℂ)‖
        ≤ ‖riemannZeta (x : ℂ) - 1‖ + ‖(1 : ℂ)‖ := norm_le_norm_sub_add _ _
      _ ≤ (1 / (x - 1) + 1) + 1 := by rw [norm_one]; linarith
      _ = 2 + 1 / (x - 1) := by ring
  exact hle_tsum.trans (htsum_eq.le.trans hnorm_x)

/-- Non-vanishing quantitative lower bound `(s.re - 1) / 3 ≤ ‖riemannZeta s‖` on `1 < s.re ≤ 2`,
derived from the `3-4-1` Euler-product inequality `DirichletCharacter.norm_LSeries_product_ge_one`. -/
theorem norm_riemannZeta_ge_third_sub_one {s : ℂ} (h1 : 1 < s.re) (h2 : s.re ≤ 2) :
    (s.re - 1) / 3 ≤ ‖riemannZeta s‖ := by
  set d : ℝ := s.re - 1
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hd_le1 : d ≤ 1 := by dsimp [d]; linarith
  let y : ℝ := s.im
  have hs_eq : (1 : ℂ) + (d : ℂ) + I * (y : ℂ) = s := by
    apply Complex.ext
    · simp [d]
    · simp [y]
  have hprod := DirichletCharacter.norm_LSeries_product_ge_one
    (N := 1) (1 : DirichletCharacter ℂ 1) hd_pos y
  have hχ_sq : ((1 : DirichletCharacter ℂ 1) ^ 2) = 1 := one_pow 2
  rw [hχ_sq] at hprod
  have hmod : L ↗(1 : DirichletCharacter ℂ 1) = L 1 := DirichletCharacter.LSeries_modOne_eq
  rw [hmod] at hprod
  have hre0 : 1 < ((1 : ℂ) + (d : ℂ)).re := by simp [hd_pos]
  have hre1 : 1 < ((1 : ℂ) + (d : ℂ) + I * (y : ℂ)).re := by simp [hd_pos]
  have hre2 : 1 < ((1 : ℂ) + (d : ℂ) + 2 * I * (y : ℂ)).re := by simp [hd_pos]
  rw [LSeries_one_eq_riemannZeta hre0, LSeries_one_eq_riemannZeta hre1,
    LSeries_one_eq_riemannZeta hre2, hs_eq, norm_mul, norm_mul, norm_pow, norm_pow] at hprod
  have hup0 : ‖riemannZeta ((1 : ℂ) + (d : ℂ))‖ ≤ 3 / d := by
    have hle := norm_riemannZeta_le_of_one_lt_re hre0
    have hre_eq : ((1 : ℂ) + (d : ℂ)).re - 1 = d := by simp
    rw [hre_eq] at hle
    have h2d : (2 : ℝ) ≤ 2 / d := by
      rw [le_div_iff₀ hd_pos]
      linarith
    calc ‖riemannZeta ((1 : ℂ) + (d : ℂ))‖
        ≤ 2 + 1 / d := hle
      _ ≤ 2 / d + 1 / d := by linarith
      _ = 3 / d := by ring
  have hup2 : ‖riemannZeta ((1 : ℂ) + (d : ℂ) + 2 * I * (y : ℂ))‖ ≤ 3 / d := by
    have hle := norm_riemannZeta_le_of_one_lt_re hre2
    have hre_eq : ((1 : ℂ) + (d : ℂ) + 2 * I * (y : ℂ)).re - 1 = d := by simp
    rw [hre_eq] at hle
    have h2d : (2 : ℝ) ≤ 2 / d := by
      rw [le_div_iff₀ hd_pos]
      linarith
    calc ‖riemannZeta ((1 : ℂ) + (d : ℂ) + 2 * I * (y : ℂ))‖
        ≤ 2 + 1 / d := hle
      _ ≤ 2 / d + 1 / d := by linarith
      _ = 3 / d := by ring
  have hpow4 : (1 : ℝ) ^ 4 ≤ ((3 / d) * ‖riemannZeta s‖) ^ 4 := by
    calc (1 : ℝ) ^ 4 = 1 := one_pow 4
      _ ≤ ‖riemannZeta ((1 : ℂ) + (d : ℂ))‖ ^ 3 * ‖riemannZeta s‖ ^ 4 *
            ‖riemannZeta ((1 : ℂ) + (d : ℂ) + 2 * I * (y : ℂ))‖ := hprod
      _ ≤ ((3 / d) ^ 3 * ‖riemannZeta s‖ ^ 4) * (3 / d) := by
          refine mul_le_mul ?_ hup2 (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hup0 3) (by positivity)
      _ = ((3 / d) * ‖riemannZeta s‖) ^ 4 := by ring
  have h1le : 1 ≤ (3 / d) * ‖riemannZeta s‖ :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4
  have hmul_d := mul_le_mul_of_nonneg_left h1le hd_pos.le
  have hd_cancel : d * ((3 / d) * ‖riemannZeta s‖) = 3 * ‖riemannZeta s‖ := by
    field_simp [hd_pos.ne']
  rw [mul_one, hd_cancel] at hmul_d
  linarith

private lemma norm_riemannZeta_le_on_half_strip {w : ℂ}
    (hre_lo : 1 / 2 ≤ w.re) (hre_hi : w.re ≤ 3) (him : 1 ≤ |w.im|) :
    ‖riemannZeta w‖ ≤ 2 * |w.im| + 8 := by
  have hw_re_pos : 0 < w.re := by linarith
  have hw_ne1 : w ≠ 1 := by
    intro h
    rw [h, one_im, abs_zero] at him
    linarith
  have hEM := norm_riemannZeta_sub_sum_le (N := 1) le_rfl hw_re_pos hw_ne1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
    Real.one_rpow] at hEM
  have hw1_ge : 1 ≤ ‖w - 1‖ := by
    have him1 : |w.im| = |(w - 1).im| := by simp
    linarith [Complex.abs_im_le_norm (w - 1)]
  have hw_norm_le : ‖w‖ ≤ |w.im| + 3 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hw_re_pos] at h1
    linarith
  have hdiv1 : 1 / ‖w - 1‖ ≤ 1 := (div_le_one (lt_of_lt_of_le zero_lt_one hw1_ge)).mpr hw1_ge
  have hdiv2 : ‖w‖ * 1 / w.re ≤ 2 * (|w.im| + 3) := by
    rw [mul_one, div_le_iff₀ hw_re_pos]
    have : (1 / 2 : ℝ) * (2 * (|w.im| + 3)) ≤ w.re * (2 * (|w.im| + 3)) :=
      mul_le_mul_of_nonneg_right hre_lo (by positivity)
    linarith
  calc ‖riemannZeta w‖
      ≤ ‖riemannZeta w - 1‖ + ‖(1 : ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ (1 + 2 * (|w.im| + 3)) + 1 := by rw [norm_one]; linarith
    _ = 2 * |w.im| + 8 := by ring

private lemma differentiableOn_riemannZeta_ball_of_im {s₀ : ℂ} {R' : ℝ}
    (hR' : R' < |s₀.im|) :
    DifferentiableOn ℂ riemannZeta (ball s₀ R') := by
  intro z hz
  refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
  intro hz1
  rw [hz1, mem_ball_iff_norm] at hz
  have him : |s₀.im| ≤ ‖(1 : ℂ) - s₀‖ := by
    have h1 := Complex.abs_im_le_norm ((1 : ℂ) - s₀)
    simpa using h1
  linarith

/-- **Zero-Distance Bound on `‖ζ'/ζ(s)‖` (`norm_logDeriv_riemannZeta_le_of_dist_zeros`):**
For `15 / 16 ≤ s.re ≤ 2` and `16 ≤ |s.im|`, if `s` avoids all zeros `ρ` of `riemannZeta` within
height `|ρ.im - s.im| ≤ 1` by distance `d ≤ ‖s - ρ‖` (`0 < d`), then
`‖logDeriv riemannZeta s‖ ≤ 4500 * log |s.im| * (1 / d + 1)`. -/
theorem norm_logDeriv_riemannZeta_le_of_dist_zeros {s : ℂ} {d : ℝ}
    (hσ_lo : 15 / 16 ≤ s.re) (hσ_hi : s.re ≤ 2) (ht : 16 ≤ |s.im|) (hd : 0 < d)
    (hdist : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im - s.im| ≤ 1 → d ≤ ‖s - ρ‖) :
    ‖logDeriv riemannZeta s‖ ≤ 4500 * Real.log |s.im| * (1 / d + 1) := by
  have hlog_ge2 : (2 : ℝ) ≤ Real.log |s.im| := by
    have h16 : (2 : ℝ) ^ 4 ≤ |s.im| := by norm_num; exact ht
    have hlog2 := half_le_log_two
    have h1 := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  by_cases hright : 7 / 6 ≤ s.re
  · have hR_pos : (0 : ℝ) < 1 / 8 := by norm_num
    have hRR' : (1 / 8 : ℝ) < 1 := by norm_num
    have hdiff : DifferentiableOn ℂ riemannZeta (ball s 1) :=
      differentiableOn_riemannZeta_ball_of_im (by linarith)
    have hs_ne0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
    have hs_ge : (1 / 18 : ℝ) ≤ ‖riemannZeta s‖ := by
      have h1 := norm_riemannZeta_ge_third_sub_one (by linarith) hσ_hi
      linarith
    have hM_sphere : ∀ w ∈ sphere s (1 / 8), ‖riemannZeta w‖ ≤ 26 := by
      intro w hw
      have hw_norm : ‖w - s‖ = 1 / 8 := mem_sphere_iff_norm.mp hw
      have hw_re_diff : |w.re - s.re| ≤ 1 / 8 := by
        calc |w.re - s.re| = |(w - s).re| := by simp
          _ ≤ ‖w - s‖ := Complex.abs_re_le_norm (w - s)
          _ = 1 / 8 := hw_norm
      rw [abs_le] at hw_re_diff
      have h1 := norm_riemannZeta_le_of_one_lt_re (s := w) (by linarith)
      have h2 : 1 / (w.re - 1) ≤ 24 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hno_zeros : ∀ ρ ∈ closedBall s ((1 / 8) / 2), riemannZeta ρ = 0 → (1 : ℝ) ≤ ‖s - ρ‖ := by
      intro ρ hρ hρ0
      have hρ_le : ‖ρ - s‖ ≤ (1 / 8) / 2 := mem_closedBall_iff_norm.mp hρ
      have hρ_re_diff : |ρ.re - s.re| ≤ 1 / 16 := by
        calc |ρ.re - s.re| = |(ρ - s).re| := by simp
          _ ≤ ‖ρ - s‖ := Complex.abs_re_le_norm (ρ - s)
          _ ≤ 1 / 16 := by linarith
      rw [abs_le] at hρ_re_diff
      exact False.elim (riemannZeta_ne_zero_of_one_le_re (by linarith) hρ0)
    have hlandau := landau_norm_logDeriv_le_of_dist_zeros hR_pos hRR' hdiff hs_ne0
      hM_sphere (mem_closedBall_self (by positivity)) zero_lt_one hno_zeros
    have hlog_ratio : Real.log (26 / ‖riemannZeta s‖) + 1 ≤ 10 := by
      have hdiv_pos : 0 < 26 / ‖riemannZeta s‖ := div_pos (by norm_num) (norm_pos_iff.mpr hs_ne0)
      have hdiv_le : 26 / ‖riemannZeta s‖ ≤ Real.exp 9 := by
        calc 26 / ‖riemannZeta s‖ ≤ 26 / (1 / 18 : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_ge
          _ ≤ (2 : ℝ) ^ 9 := by norm_num
          _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ zero_le_two h2_le_e 9
          _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
      have hl := Real.log_le_log hdiv_pos hdiv_le
      rw [Real.log_exp] at hl
      linarith
    have h4020 : ‖logDeriv riemannZeta s‖ ≤ 4020 := by
      calc ‖logDeriv riemannZeta s‖
          ≤ (2 / (1 : ℝ) + 50 / (1 / 8 : ℝ)) * (Real.log (26 / ‖riemannZeta s‖) + 1) := hlandau
        _ ≤ 402 * 10 := by norm_num; linarith
        _ = 4020 := by norm_num
    have h1d_nn : 0 ≤ 1 / d := by positivity
    have hrhs_ge : 9000 ≤ 4500 * Real.log |s.im| * (1 / d + 1) := by
      calc (9000 : ℝ) = 4500 * 2 * 1 := by norm_num
        _ ≤ 4500 * Real.log |s.im| * (1 / d + 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hlog_ge2 (by norm_num))
              (by linarith) zero_le_one (by positivity)
    linarith
  · -- Near-1 strip 15/16 ≤ s.re < 7/6: center Landau disk at s₀ = 17/16 + I * s.im, R = 9/16
    let s₀ : ℂ := ((17 / 16 : ℝ) : ℂ) + I * (s.im : ℂ)
    have hs₀_re : s₀.re = 17 / 16 := by simp [s₀]
    have hs₀_im : s₀.im = s.im := by simp [s₀]
    have hR_pos : (0 : ℝ) < 9 / 16 := by norm_num
    have hRR' : (9 / 16 : ℝ) < 1 := by norm_num
    have hdiff : DifferentiableOn ℂ riemannZeta (ball s₀ 1) :=
      differentiableOn_riemannZeta_ball_of_im (by rw [hs₀_im]; linarith)
    have hs₀_ne0 : riemannZeta s₀ ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by rw [hs₀_re]; norm_num)
    have hs₀_ge : (1 / 48 : ℝ) ≤ ‖riemannZeta s₀‖ := by
      have h1 := norm_riemannZeta_ge_third_sub_one (s := s₀)
        (by rw [hs₀_re]; norm_num) (by rw [hs₀_re]; norm_num)
      rw [hs₀_re] at h1
      linarith
    have hs_mem_q : s ∈ closedBall s₀ ((9 / 16 : ℝ) / 4) := by
      rw [mem_closedBall_iff_norm]
      have hsub : s - s₀ = ((s.re - 17 / 16 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [hs₀_re]
        · simp [hs₀_im]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    let M : ℝ := 2 * |s.im| + 10
    have hM_sphere : ∀ w ∈ sphere s₀ (9 / 16), ‖riemannZeta w‖ ≤ M := by
      intro w hw
      have hw_norm : ‖w - s₀‖ = 9 / 16 := mem_sphere_iff_norm.mp hw
      have hw_re_diff : |w.re - 17 / 16| ≤ 9 / 16 := by
        calc |w.re - 17 / 16| = |(w - s₀).re| := by simp [hs₀_re]
          _ ≤ ‖w - s₀‖ := Complex.abs_re_le_norm (w - s₀)
          _ = 9 / 16 := hw_norm
      have hw_im_diff : |w.im - s.im| ≤ 9 / 16 := by
        calc |w.im - s.im| = |(w - s₀).im| := by simp [hs₀_im]
          _ ≤ ‖w - s₀‖ := Complex.abs_im_le_norm (w - s₀)
          _ = 9 / 16 := hw_norm
      rw [abs_le] at hw_re_diff
      have hw_im_hi : |w.im| ≤ |s.im| + 1 := by
        have h1 : |w.im| - |s.im| ≤ |w.im - s.im| := abs_sub_abs_le_abs_sub w.im s.im
        linarith
      have hw_im_lo : 1 ≤ |w.im| := by
        have h1 : |s.im| - |w.im| ≤ |s.im - w.im| := abs_sub_abs_le_abs_sub s.im w.im
        rw [abs_sub_comm] at h1
        linarith
      have hstrip := norm_riemannZeta_le_on_half_strip
        (by linarith : (1 / 2 : ℝ) ≤ w.re) (by linarith : w.re ≤ 3) hw_im_lo
      dsimp [M]
      linarith
    have hzeros_dist : ∀ ρ ∈ closedBall s₀ ((9 / 16 : ℝ) / 2), riemannZeta ρ = 0 → d ≤ ‖s - ρ‖ := by
      intro ρ hρ hρ0
      have hρ_le : ‖ρ - s₀‖ ≤ (9 / 16 : ℝ) / 2 := mem_closedBall_iff_norm.mp hρ
      have hρ_im : |ρ.im - s.im| ≤ 1 := by
        calc |ρ.im - s.im| = |(ρ - s₀).im| := by simp [hs₀_im]
          _ ≤ ‖ρ - s₀‖ := Complex.abs_im_le_norm (ρ - s₀)
          _ ≤ 1 := by linarith
      exact hdist ρ hρ0 hρ_im
    have hlandau := landau_norm_logDeriv_le_of_dist_zeros hR_pos hRR' hdiff hs₀_ne0
      hM_sphere hs_mem_q hd hzeros_dist
    have hlog_ratio : Real.log (M / ‖riemannZeta s₀‖) + 1 ≤ 5 * Real.log |s.im| := by
      have hM_pos : 0 < M := by dsimp [M]; positivity
      have hdiv_pos : 0 < M / ‖riemannZeta s₀‖ := div_pos hM_pos (norm_pos_iff.mpr hs₀_ne0)
      have h128 : (128 : ℝ) ≤ Real.exp 7 := by
        calc (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
          _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ zero_le_two h2_le_e 7
          _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
      have hdiv_le : M / ‖riemannZeta s₀‖ ≤ Real.exp 7 * |s.im| := by
        calc M / ‖riemannZeta s₀‖ ≤ M / (1 / 48 : ℝ) :=
              div_le_div_of_nonneg_left hM_pos.le (by norm_num) hs₀_ge
          _ = 96 * |s.im| + 480 := by dsimp [M]; ring
          _ ≤ 128 * |s.im| := by linarith
          _ ≤ Real.exp 7 * |s.im| := mul_le_mul_of_nonneg_right h128 (by positivity)
      have hl := Real.log_le_log hdiv_pos hdiv_le
      rw [Real.log_mul (Real.exp_pos 7).ne' (by positivity), Real.log_exp] at hl
      linarith
    have hcoeff : 2 / d + 50 / (9 / 16 : ℝ) ≤ 900 * (1 / d + 1) := by
      have h1d_nn : 0 ≤ 1 / d := by positivity
      have h2d : 2 / d = 2 * (1 / d) := by ring
      linarith
    have hs₀_le_M : ‖riemannZeta s₀‖ ≤ M :=
      norm_closedBall_le_of_sphere_le hR_pos hRR' hdiff hM_sphere s₀
        (mem_closedBall_self hR_pos.le)
    have hlog_nn : 0 ≤ Real.log (M / ‖riemannZeta s₀‖) + 1 := by
      have : 0 ≤ Real.log (M / ‖riemannZeta s₀‖) :=
        Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hs₀_ne0)).mpr hs₀_le_M)
      linarith
    calc ‖logDeriv riemannZeta s‖
        ≤ (2 / d + 50 / (9 / 16 : ℝ)) * (Real.log (M / ‖riemannZeta s₀‖) + 1) := hlandau
      _ ≤ (900 * (1 / d + 1)) * (5 * Real.log |s.im|) :=
          mul_le_mul hcoeff hlog_ratio hlog_nn (by positivity)
      _ = 4500 * Real.log |s.im| * (1 / d + 1) := by ring

/-- **Quadratic-Logarithmic `ζ'/ζ` Bound Away from Zeros (`norm_logDeriv_riemannZeta_le_log_sq`):**
If `15 / 16 ≤ s.re ≤ 2`, `16 ≤ |s.im|`, and `s` avoids all zeros `ρ` of `riemannZeta` within
`|ρ.im - s.im| ≤ 1` by `1 / (C₁ * log |s.im|) ≤ ‖s - ρ‖` (`0 < C₁`), then
`‖logDeriv riemannZeta s‖ ≤ 4500 * (C₁ + 1) * (log |s.im|) ^ 2`. -/
theorem norm_logDeriv_riemannZeta_le_log_sq {s : ℂ} {C₁ : ℝ}
    (hC₁ : 0 < C₁) (hσ_lo : 15 / 16 ≤ s.re) (hσ_hi : s.re ≤ 2) (ht : 16 ≤ |s.im|)
    (hdist : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im - s.im| ≤ 1 →
      1 / (C₁ * Real.log |s.im|) ≤ ‖s - ρ‖) :
    ‖logDeriv riemannZeta s‖ ≤ 4500 * (C₁ + 1) * (Real.log |s.im|) ^ 2 := by
  have hlog_ge2 : (2 : ℝ) ≤ Real.log |s.im| := by
    have h16 : (2 : ℝ) ^ 4 ≤ |s.im| := by norm_num; exact ht
    have hlog2 := half_le_log_two
    have h1 := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hd_pos : 0 < 1 / (C₁ * Real.log |s.im|) := by positivity
  have hbase := norm_logDeriv_riemannZeta_le_of_dist_zeros hσ_lo hσ_hi ht hd_pos hdist
  rw [one_div_one_div] at hbase
  calc ‖logDeriv riemannZeta s‖
      ≤ 4500 * Real.log |s.im| * (C₁ * Real.log |s.im| + 1) := hbase
    _ ≤ 4500 * Real.log |s.im| * (C₁ * Real.log |s.im| + Real.log |s.im|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = 4500 * (C₁ + 1) * (Real.log |s.im|) ^ 2 := by ring

/-- Quantitative pole bound `(-logDeriv riemannZeta (1 + d)).re ≤ 1 / d + C_pole` on `0 < d ≤ 1 / 2`. -/
theorem exists_neg_re_logDeriv_riemannZeta_pole_bound :
    ∃ C_pole : ℝ, 0 < C_pole ∧
      ∀ d : ℝ, 0 < d → d ≤ 1 / 2 →
        (-logDeriv riemannZeta ((1 + d : ℝ) : ℂ)).re ≤ 1 / d + C_pole := by
  have hz1_ne : ∀ x ∈ Icc (1 : ℝ) (3 / 2), riemannZeta₁ (x : ℂ) ≠ 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hEq | hlt
    · rw [← hEq, Complex.ofReal_one, riemannZeta₁_one]
      exact one_ne_zero
    · have hx_ne1 : (x : ℂ) ≠ 1 := by
        intro h
        have : x = 1 := Complex.ofReal_inj.mp h
        linarith
      have hzeta_ne : riemannZeta (x : ℂ) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simpa using hx.1)
      rw [riemannZeta_eq_inv_sub_mul hx_ne1] at hzeta_ne
      exact right_ne_zero_of_mul hzeta_ne
  have hderiv_z1_cont : Continuous (deriv riemannZeta₁) := by
    have hd : DifferentiableOn ℂ (deriv riemannZeta₁) univ :=
      (differentiable_riemannZeta₁.differentiableOn (s := univ)).deriv isOpen_univ
    exact continuousOn_univ.mp hd.continuousOn
  let ψ : ℝ → ℝ := fun x => ‖deriv riemannZeta₁ (x : ℂ) / riemannZeta₁ (x : ℂ)‖
  have hψ_cont : ContinuousOn ψ (Icc (1 : ℝ) (3 / 2)) := by
    have hc1 : ContinuousOn (fun x : ℝ => deriv riemannZeta₁ (x : ℂ)) (Icc 1 (3 / 2)) :=
      (hderiv_z1_cont.comp Complex.continuous_ofReal).continuousOn
    have hc2 : ContinuousOn (fun x : ℝ => riemannZeta₁ (x : ℂ)) (Icc 1 (3 / 2)) :=
      (differentiable_riemannZeta₁.continuous.comp Complex.continuous_ofReal).continuousOn
    exact (hc1.div hc2 hz1_ne).norm
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
  refine ⟨max 1 C₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀), ?_⟩
  intro d hd_pos hd_hi
  let x : ℝ := 1 + d
  have hx_mem : x ∈ Icc (1 : ℝ) (3 / 2) := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hs_ne1 : (x : ℂ) ≠ 1 := by
    intro h
    have : x = 1 := Complex.ofReal_inj.mp h
    dsimp [x] at this
    linarith
  have hsub_ne : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
  have hz1_x_ne : riemannZeta₁ (x : ℂ) ≠ 0 := hz1_ne x hx_mem
  have hld_eq : logDeriv riemannZeta (x : ℂ) =
      -((x : ℂ) - 1)⁻¹ + deriv riemannZeta₁ (x : ℂ) / riemannZeta₁ (x : ℂ) := by
    rw [logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs_ne1,
      riemannZeta_eq_inv_sub_mul hs_ne1]
    field_simp [hsub_ne, hz1_x_ne]
  have hsub_d : (x : ℂ) - 1 = (d : ℂ) := by
    dsimp [x]
    push_cast
    ring
  change (-logDeriv riemannZeta (x : ℂ)).re ≤ 1 / d + max 1 C₀
  rw [hld_eq, hsub_d]
  have hre_inv : (((d : ℂ))⁻¹).re = 1 / d := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hre_rem : (-(deriv riemannZeta₁ (x : ℂ) / riemannZeta₁ (x : ℂ))).re ≤ max 1 C₀ := by
    calc (-(deriv riemannZeta₁ (x : ℂ) / riemannZeta₁ (x : ℂ))).re
        ≤ ‖-(deriv riemannZeta₁ (x : ℂ) / riemannZeta₁ (x : ℂ))‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ = ψ x := norm_neg _
      _ ≤ C₀ := (le_abs_self (ψ x)).trans (by simpa [Real.norm_eq_abs] using hC₀ x hx_mem)
      _ ≤ max 1 C₀ := le_max_right 1 C₀
  have hneg_add : (-(-((d : ℂ)⁻¹) + deriv riemannZeta₁ (x : ℂ) / riemannZeta₁ (x : ℂ))).re =
      (((d : ℂ))⁻¹).re + (-(deriv riemannZeta₁ (x : ℂ) / riemannZeta₁ (x : ℂ))).re := by
    simp only [neg_add_rev, neg_neg, add_re]
    ring
  rw [hneg_add, hre_inv]
  linarith

/-- **De la Vallée Poussin `3-4-1` Trigonometric Inequality on `-ζ'/ζ` (`neg_re_logDeriv_three_four_one_nonneg`):**
For every `σ > 1` and `γ : ℝ`,
`0 ≤ 3 * (-logDeriv riemannZeta σ).re + 4 * (-logDeriv riemannZeta (σ + I * γ)).re + (-logDeriv riemannZeta (σ + 2 * I * γ)).re`. -/
theorem neg_re_logDeriv_three_four_one_nonneg {σ : ℝ} (hσ : 1 < σ) (γ : ℝ) :
    0 ≤ 3 * (-logDeriv riemannZeta (σ : ℂ)).re +
      4 * (-logDeriv riemannZeta ((σ : ℂ) + I * (γ : ℂ))).re +
      (-logDeriv riemannZeta ((σ : ℂ) + 2 * I * (γ : ℂ))).re := by
  let s₀ : ℂ := (σ : ℂ)
  let s₁ : ℂ := (σ : ℂ) + I * (γ : ℂ)
  let s₂ : ℂ := (σ : ℂ) + 2 * I * (γ : ℂ)
  have hs₀ : 1 < s₀.re := by simpa [s₀] using hσ
  have hs₁ : 1 < s₁.re := by simp [s₁, hσ]
  have hs₂ : 1 < s₂.re := by simp [s₂, hσ]
  have hL_eq : ∀ {s : ℂ}, 1 < s.re → (-logDeriv riemannZeta s) = L ↗Λ s := by
    intro s hs
    rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  change 0 ≤ 3 * (-logDeriv riemannZeta s₀).re +
    4 * (-logDeriv riemannZeta s₁).re + (-logDeriv riemannZeta s₂).re
  rw [hL_eq hs₀, hL_eq hs₁, hL_eq hs₂]
  have hsum₀ : Summable (LSeries.term ↗Λ s₀) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs₀
  have hsum₁ : Summable (LSeries.term ↗Λ s₁) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs₁
  have hsum₂ : Summable (LSeries.term ↗Λ s₂) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs₂
  have hr₀ : Summable (fun n : ℕ => (LSeries.term ↗Λ s₀ n).re) :=
    (Complex.hasSum_re hsum₀.hasSum).summable
  have hr₁ : Summable (fun n : ℕ => (LSeries.term ↗Λ s₁ n).re) :=
    (Complex.hasSum_re hsum₁.hasSum).summable
  have hr₂ : Summable (fun n : ℕ => (LSeries.term ↗Λ s₂ n).re) :=
    (Complex.hasSum_re hsum₂.hasSum).summable
  change 0 ≤ 3 * (∑' n : ℕ, LSeries.term ↗Λ s₀ n).re +
    4 * (∑' n : ℕ, LSeries.term ↗Λ s₁ n).re + (∑' n : ℕ, LSeries.term ↗Λ s₂ n).re
  rw [Complex.re_tsum hsum₀, Complex.re_tsum hsum₁, Complex.re_tsum hsum₂,
    ← tsum_mul_left, ← tsum_mul_left, ← (hr₀.mul_left 3).tsum_add (hr₁.mul_left 4),
    ← ((hr₀.mul_left 3).add (hr₁.mul_left 4)).tsum_add hr₂]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hterm_re : ∀ s : ℂ,
        (LSeries.term ↗Λ s n).re =
          (Λ n) * (n : ℝ) ^ (-s.re) * Real.cos (-(s.im) * Real.log (n : ℝ)) := by
      intro s
      have h0 : (↗Λ : ℕ → ℂ) 0 = 0 := by simp
      rw [LSeries.term_def₀ h0, natCast_cpow_neg_eq hn1 s]
      have hexp : expPhase (-(s.im / (2 * Real.pi)) * Real.log (n : ℝ)) =
          Complex.exp (((-(s.im) * Real.log (n : ℝ) : ℝ) : ℂ) * I) := by
        dsimp [expPhase]
        congr 1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        push_cast
        field_simp [hpi]
      have hmul : (↗Λ : ℕ → ℂ) n *
            ((((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * expPhase (-(s.im / (2 * Real.pi)) * Real.log (n : ℝ))) =
          (((Λ n * (n : ℝ) ^ (-s.re) : ℝ) : ℂ)) *
            Complex.exp (((-(s.im) * Real.log (n : ℝ) : ℝ) : ℂ) * I) := by
        rw [hexp]
        push_cast
        ring
      rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [hterm_re s₀, hterm_re s₁, hterm_re s₂]
    have hs₀_re : s₀.re = σ := by simp [s₀]
    have hs₀_im : s₀.im = 0 := by simp [s₀]
    have hs₁_re : s₁.re = σ := by simp [s₁]
    have hs₁_im : s₁.im = γ := by simp [s₁]
    have hs₂_re : s₂.re = σ := by simp [s₂]
    have hs₂_im : s₂.im = 2 * γ := by simp [s₂]
    rw [hs₀_re, hs₀_im, hs₁_re, hs₁_im, hs₂_re, hs₂_im]
    let θ : ℝ := -γ * Real.log (n : ℝ)
    have hcos0 : -(0 : ℝ) * Real.log (n : ℝ) = 0 := by ring
    have hcos2 : -(2 * γ) * Real.log (n : ℝ) = 2 * θ := by dsimp [θ]; ring
    rw [hcos0, Real.cos_zero, hcos2]
    have htrig : 3 * ((Λ n) * (n : ℝ) ^ (-σ) * 1) +
        4 * ((Λ n) * (n : ℝ) ^ (-σ) * Real.cos θ) +
        (Λ n) * (n : ℝ) ^ (-σ) * Real.cos (2 * θ) =
        (Λ n) * (n : ℝ) ^ (-σ) * (2 * (1 + Real.cos θ) ^ 2) := by
      rw [Real.cos_two_mul]
      ring
    rw [htrig]
    have hΛ_nn : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    positivity

private lemma littlewood_zfr_disk_bound {k : ℕ} {γ t₀ d : ℝ}
    (hk1 : 1 ≤ k) (hγ_ge16 : 16 ≤ γ)
    (ht₀_lo : γ ≤ t₀) (ht₀_hi : t₀ ≤ 2 * γ)
    (hd_def : d = (1 / 4000 : ℝ) * Real.log (Real.log γ) / Real.log γ)
    (hd_pos : 0 < d) (hd_le_half : d ≤ 1 / 2)
    (hL₂_ge1 : 1 ≤ Real.log (Real.log γ))
    (hL₁_ge_48000 : 48000 ≤ Real.log γ)
    (hk_add1_gt : Real.log (Real.log γ) / 4 < (k : ℝ) + 1)
    (hexp_k_le : Real.exp (((k : ℝ) + 10) ^ 4) ≤ γ - 1)
    (hinv_R_le : 1 / weylEta k ≤ 48 * (Real.log γ) ^ (1 / 2 : ℝ))
    (hL₁_half_L₂ : (Real.log γ) ^ (1 / 2 : ℝ) * Real.log (Real.log γ) ≤
      (1 / 800 : ℝ) * (Real.log γ / Real.log (Real.log γ))) :
    let s_c : ℂ := ((1 + d : ℝ) : ℂ) + I * (t₀ : ℂ)
    ((-logDeriv riemannZeta s_c).re ≤
        415 * (Real.log γ / Real.log (Real.log γ))) ∧
      (∀ ρ₀ ∈ closedBall s_c (weylEta k / 2), riemannZeta ρ₀ = 0 →
        (-logDeriv riemannZeta s_c).re ≤
          -((1 / (s_c - ρ₀)).re) + 415 * (Real.log γ / Real.log (Real.log γ))) := by
  dsimp only
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨L₁, hL₁_def⟩ : ∃ L₁ : ℝ, L₁ = Real.log γ := ⟨Real.log γ, rfl⟩
  rw [← hL₁_def] at hd_def hL₂_ge1 hL₁_ge_48000 hk_add1_gt hinv_R_le hL₁_half_L₂ ⊢
  have hL₁_pos : 0 < L₁ := by linarith
  obtain ⟨L₂, hL₂_def⟩ : ∃ L₂ : ℝ, L₂ = Real.log L₁ := ⟨Real.log L₁, rfl⟩
  rw [← hL₂_def] at hd_def hL₂_ge1 hk_add1_gt hL₁_half_L₂ ⊢
  have hL₂_pos : 0 < L₂ := by linarith
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = weylEta k := ⟨weylEta k, rfl⟩
  rw [← hR_def] at hinv_R_le ⊢
  have hR_pos : 0 < R := by rw [hR_def]; exact weylEta_pos k
  have hR_le_q : R ≤ 1 / 4 := by rw [hR_def]; exact weylEta_le_quarter k
  have hRR' : R < 1 := by linarith
  obtain ⟨s_c, hsc_def⟩ : ∃ s_c : ℂ, s_c = ((1 + d : ℝ) : ℂ) + I * (t₀ : ℂ) := ⟨_, rfl⟩
  rw [← hsc_def]
  have hsc_re : s_c.re = 1 + d := by
    rw [hsc_def]
    simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have hsc_im : s_c.im = t₀ := by
    rw [hsc_def]
    simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have hdiff : DifferentiableOn ℂ riemannZeta (ball s_c 1) := by
    refine differentiableOn_riemannZeta_ball_of_im ?_
    rw [hsc_im, abs_of_pos (lt_of_lt_of_le hγ_pos ht₀_lo)]
    linarith
  have hsc_ne0 : riemannZeta s_c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hsc_re]; linarith)
  have hsc_ge : d / 3 ≤ ‖riemannZeta s_c‖ := by
    have h1 := norm_riemannZeta_ge_third_sub_one (s := s_c)
      (by rw [hsc_re]; linarith) (by rw [hsc_re]; linarith)
    rw [hsc_re] at h1
    linarith
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = (3 * γ) ^ (R / ((k : ℝ) + 1)) * (Real.log (3 * γ)) ^ 2 :=
    ⟨_, rfl⟩
  have hM_sphere : ∀ w ∈ sphere s_c R, ‖riemannZeta w‖ ≤ M := by
    intro w hw
    have hw_norm : ‖w - s_c‖ = R := mem_sphere_iff_norm.mp hw
    have hw_re_diff : |w.re - (1 + d)| ≤ R := by
      calc |w.re - (1 + d)| = |(w - s_c).re| := by rw [sub_re, hsc_re]
        _ ≤ ‖w - s_c‖ := Complex.abs_re_le_norm (w - s_c)
        _ = R := hw_norm
    have hw_im_diff : |w.im - t₀| ≤ R := by
      calc |w.im - t₀| = |(w - s_c).im| := by rw [sub_im, hsc_im]
        _ ≤ ‖w - s_c‖ := Complex.abs_im_le_norm (w - s_c)
        _ = R := hw_norm
    rw [abs_le] at hw_re_diff hw_im_diff
    have hw_im_pos : 0 < w.im := by linarith
    have hw_abs_im : |w.im| = w.im := abs_of_pos hw_im_pos
    have hw_im_lo : Real.exp (((k : ℝ) + 10) ^ 4) ≤ |w.im| := by
      rw [hw_abs_im]; linarith
    have hw_im_hi : |w.im| ≤ 3 * γ := by
      rw [hw_abs_im]; linarith
    have hw_near := norm_riemannZeta_near_one_le hk1
      (s := w) (by rw [← hR_def]; linarith) (by linarith) hw_im_lo
    rw [← hR_def] at hw_near
    have hlog_w_nn : 0 ≤ Real.log |w.im| :=
      Real.log_nonneg (by rw [hw_abs_im]; linarith)
    have hlog_w_le : Real.log |w.im| ≤ Real.log (3 * γ) :=
      Real.log_le_log (by positivity) hw_im_hi
    rw [hM_def]
    calc ‖riemannZeta w‖
        ≤ |w.im| ^ (R / ((k : ℝ) + 1)) * (Real.log |w.im|) ^ 2 := hw_near
      _ ≤ (3 * γ) ^ (R / ((k : ℝ) + 1)) * (Real.log (3 * γ)) ^ 2 :=
          mul_le_mul
            (Real.rpow_le_rpow (by positivity) hw_im_hi (by positivity))
            (pow_le_pow_left₀ hlog_w_nn hlog_w_le 2)
            (sq_nonneg _) (by positivity)
  have hre_zeros : ∀ z ∈ closedBall s_c (R / 2), riemannZeta z = 0 → z.re ≤ s_c.re := by
    intro z _ hz0
    have hz_lt1 : z.re < 1 := by
      by_contra hge1
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge1) hz0
    rw [hsc_re]
    linarith
  obtain ⟨hL1, hL2⟩ :=
    landau_neg_re_logDeriv_center_le hR_pos hRR' hdiff hsc_ne0 hM_sphere hre_zeros
  have herr_le : (50 / R) * (Real.log (M / ‖riemannZeta s_c‖) + 1) ≤ 415 * (L₁ / L₂) := by
    have h3γ_le_sq : 3 * γ ≤ γ ^ 2 := by nlinarith
    have hpow_3γ : (3 * γ) ^ (R / ((k : ℝ) + 1)) ≤ γ ^ (2 * R / ((k : ℝ) + 1)) := by
      calc (3 * γ) ^ (R / ((k : ℝ) + 1))
          ≤ (γ ^ 2) ^ (R / ((k : ℝ) + 1)) :=
            Real.rpow_le_rpow (by positivity) h3γ_le_sq (by positivity)
        _ = γ ^ (2 * R / ((k : ℝ) + 1)) := by
            rw [← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ_pos.le]
            congr 1; push_cast; ring
    have hlog_3γ : Real.log (3 * γ) ≤ 2 * L₁ := by
      have h1 := Real.log_le_log (by positivity) h3γ_le_sq
      rw [Real.log_pow, ← hL₁_def] at h1
      push_cast at h1
      exact h1
    have hlog_3γ_nn : 0 ≤ Real.log (3 * γ) := Real.log_nonneg (by linarith)
    have hsq_log : (Real.log (3 * γ)) ^ 2 ≤ 4 * L₁ ^ 2 := by
      calc (Real.log (3 * γ)) ^ 2 ≤ (2 * L₁) ^ 2 :=
            pow_le_pow_left₀ hlog_3γ_nn hlog_3γ 2
        _ = 4 * L₁ ^ 2 := by ring
    have h3d_le : 3 / d ≤ 12000 * L₁ := by
      have h3d_eq : 3 / d = 12000 * (L₁ / L₂) := by
        rw [hd_def]
        field_simp [hL₁_pos.ne', hL₂_pos.ne']
        ring
      rw [h3d_eq]
      have hdiv_le : L₁ / L₂ ≤ L₁ := div_le_self hL₁_pos.le hL₂_ge1
      linarith
    have hM_pos : 0 < M := by
      rw [hM_def]
      have hlog3_pos : 0 < Real.log (3 * γ) := Real.log_pos (by linarith)
      positivity
    have hratio_le : M / ‖riemannZeta s_c‖ ≤ γ ^ (2 * R / ((k : ℝ) + 1)) * L₁ ^ 4 := by
      calc M / ‖riemannZeta s_c‖
          ≤ M / (d / 3) := div_le_div_of_nonneg_left hM_pos.le (by positivity) hsc_ge
        _ = (3 * γ) ^ (R / ((k : ℝ) + 1)) * ((Real.log (3 * γ)) ^ 2 * (3 / d)) := by
            rw [hM_def]; ring
        _ ≤ γ ^ (2 * R / ((k : ℝ) + 1)) * ((4 * L₁ ^ 2) * (12000 * L₁)) := by
            refine mul_le_mul hpow_3γ
              (mul_le_mul hsq_log h3d_le (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = γ ^ (2 * R / ((k : ℝ) + 1)) * ((48000 : ℝ) * L₁ ^ 3) := by ring
        _ ≤ γ ^ (2 * R / ((k : ℝ) + 1)) * (L₁ * L₁ ^ 3) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hL₁_ge_48000 (by positivity)) (by positivity)
        _ = γ ^ (2 * R / ((k : ℝ) + 1)) * L₁ ^ 4 := by ring
    have hlog_ratio_le :
        Real.log (M / ‖riemannZeta s_c‖) + 1 ≤
          (2 * R / ((k : ℝ) + 1)) * L₁ + 5 * L₂ := by
      have hdiv_pos : 0 < M / ‖riemannZeta s_c‖ :=
        div_pos hM_pos (norm_pos_iff.mpr hsc_ne0)
      have hl := Real.log_le_log hdiv_pos hratio_le
      rw [Real.log_mul (Real.rpow_pos_of_pos hγ_pos _).ne' (pow_ne_zero 4 hL₁_pos.ne'),
        Real.log_rpow hγ_pos, ← hL₁_def, Real.log_pow, ← hL₂_def] at hl
      push_cast at hl
      linarith
    have hterm_k : (100 / ((k : ℝ) + 1)) * L₁ ≤ 400 * (L₁ / L₂) := by
      have h1 : 100 / ((k : ℝ) + 1) ≤ 100 / (L₂ / 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hk_add1_gt.le
      calc (100 / ((k : ℝ) + 1)) * L₁
          ≤ (100 / (L₂ / 4)) * L₁ := mul_le_mul_of_nonneg_right h1 hL₁_pos.le
        _ = 400 * (L₁ / L₂) := by ring
    calc (50 / R) * (Real.log (M / ‖riemannZeta s_c‖) + 1)
        ≤ (50 / R) * ((2 * R / ((k : ℝ) + 1)) * L₁ + 5 * L₂) :=
          mul_le_mul_of_nonneg_left hlog_ratio_le (by positivity)
      _ = (100 / ((k : ℝ) + 1)) * L₁ + 250 * (1 / R) * L₂ := by
          field_simp [hR_pos.ne']
          ring
      _ ≤ 400 * (L₁ / L₂) + 250 * (48 * L₁ ^ (1 / 2 : ℝ)) * L₂ := by
          have h2 : 250 * (1 / R) * L₂ ≤ 250 * (48 * L₁ ^ (1 / 2 : ℝ)) * L₂ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_R_le (by norm_num)) hL₂_pos.le
          linarith
      _ = 400 * (L₁ / L₂) + 12000 * (L₁ ^ (1 / 2 : ℝ) * L₂) := by ring
      _ ≤ 400 * (L₁ / L₂) + 12000 * ((1 / 800 : ℝ) * (L₁ / L₂)) := by
          have h3 := mul_le_mul_of_nonneg_left hL₁_half_L₂ (by norm_num : (0 : ℝ) ≤ 12000)
          linarith
      _ = 415 * (L₁ / L₂) := by ring
  exact ⟨hL1.trans herr_le, fun ρ₀ hρ₀ hρ₀_z => (hL2 ρ₀ hρ₀ hρ₀_z).trans (by linarith)⟩

private lemma littlewood_zfr_large_height {C_pole : ℝ} (hC_pole : 0 < C_pole)
    (hpole : ∀ d : ℝ, 0 < d → d ≤ 1 / 2 →
      (-logDeriv riemannZeta ((1 + d : ℝ) : ℂ)).re ≤ 1 / d + C_pole) :
    let T₀ : ℝ := Real.exp (Real.exp (200000 + 12 * C_pole))
    ∀ ρ : ℂ, riemannZeta ρ = 0 → T₀ ≤ ρ.im →
      ρ.re ≤ 1 - (1 / 40000) * Real.log (Real.log ρ.im) / Real.log ρ.im := by
  dsimp only
  obtain ⟨T₀, hT₀_def⟩ : ∃ T₀ : ℝ, T₀ = Real.exp (Real.exp (200000 + 12 * C_pole)) := ⟨_, rfl⟩
  rw [← hT₀_def]
  intro ρ hρ_zero hγ_ge
  obtain ⟨γ, hγ_def⟩ : ∃ γ : ℝ, γ = ρ.im := ⟨ρ.im, rfl⟩
  rw [← hγ_def] at hγ_ge ⊢
  have hT₀_pos : 0 < T₀ := by rw [hT₀_def]; exact Real.exp_pos _
  have hγ_pos : 0 < γ := lt_of_lt_of_le hT₀_pos hγ_ge
  obtain ⟨L₁, hL₁_def⟩ : ∃ L₁ : ℝ, L₁ = Real.log γ := ⟨Real.log γ, rfl⟩
  rw [← hL₁_def]
  have hL₁_ge_exp : Real.exp (200000 + 12 * C_pole) ≤ L₁ := by
    rw [hL₁_def, ← Real.log_exp (Real.exp (200000 + 12 * C_pole)), ← hT₀_def]
    exact Real.log_le_log hT₀_pos hγ_ge
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le (Real.exp_pos _) hL₁_ge_exp
  obtain ⟨L₂, hL₂_def⟩ : ∃ L₂ : ℝ, L₂ = Real.log L₁ := ⟨Real.log L₁, rfl⟩
  rw [← hL₂_def]
  have hL₂_ge_base : 200000 + 12 * C_pole ≤ L₂ := by
    rw [hL₂_def, ← Real.log_exp (200000 + 12 * C_pole)]
    exact Real.log_le_log (Real.exp_pos _) hL₁_ge_exp
  have hL₂_ge : 200000 ≤ L₂ := by linarith
  have hL₂_pos : 0 < L₂ := by linarith
  have hL₁_exp : Real.exp L₂ = L₁ := by
    rw [hL₂_def]
    exact Real.exp_log hL₁_pos
  have hγ_exp : Real.exp L₁ = γ := by
    rw [hL₁_def]
    exact Real.exp_log hγ_pos
  -- Elementary growth inequalities between L₂ and L₁ = exp L₂
  have hL₂_5 : 1 + (L₂ / 5) ^ 5 ≤ L₁ := by
    have hbinom : 1 + (L₂ / 5) ^ 5 ≤ (1 + L₂ / 5) ^ 5 := by
      have hd : (1 + L₂ / 5) ^ 5 - (1 + (L₂ / 5) ^ 5) =
          5 * (L₂ / 5) + 10 * (L₂ / 5) ^ 2 + 10 * (L₂ / 5) ^ 3 + 5 * (L₂ / 5) ^ 4 := by ring
      have hnn : 0 ≤ 5 * (L₂ / 5) + 10 * (L₂ / 5) ^ 2 + 10 * (L₂ / 5) ^ 3 + 5 * (L₂ / 5) ^ 4 := by
        positivity
      linarith
    calc 1 + (L₂ / 5) ^ 5
        ≤ (1 + L₂ / 5) ^ 5 := hbinom
      _ ≤ (Real.exp (L₂ / 5)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L₂ / 5)]) 5
      _ = Real.exp L₂ := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = L₁ := hL₁_exp
  have hL₂_quarter : 1 + L₂ / 4 ≤ L₁ ^ (1 / 4 : ℝ) := by
    calc 1 + L₂ / 4 ≤ Real.exp (L₂ / 4) := by linarith [Real.add_one_le_exp (L₂ / 4)]
      _ = L₁ ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_def_of_pos hL₁_pos, ← hL₂_def]
          congr 1; ring
  have hL₂_half_prod : 800 * L₁ ^ (1 / 2 : ℝ) * L₂ ^ 2 ≤ L₁ := by
    have hcube : (L₂ / 6) ^ 3 ≤ L₁ ^ (1 / 2 : ℝ) := by
      have h1 : L₂ / 6 ≤ Real.exp (L₂ / 6) := by linarith [Real.add_one_le_exp (L₂ / 6)]
      calc (L₂ / 6) ^ 3
          ≤ (Real.exp (L₂ / 6)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ = Real.exp (L₂ / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = L₁ ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_def_of_pos hL₁_pos, ← hL₂_def]
            congr 1; ring
    have h800 : 800 * L₂ ^ 2 ≤ (L₂ / 6) ^ 3 := by
      have hsub : (L₂ / 6) ^ 3 - 800 * L₂ ^ 2 = ((L₂ - 172800) / 216) * L₂ ^ 2 := by ring
      have hnn : 0 ≤ ((L₂ - 172800) / 216) * L₂ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg L₂)
      linarith
    have h800_half : 800 * L₂ ^ 2 ≤ L₁ ^ (1 / 2 : ℝ) := h800.trans hcube
    calc 800 * L₁ ^ (1 / 2 : ℝ) * L₂ ^ 2
        = L₁ ^ (1 / 2 : ℝ) * (800 * L₂ ^ 2) := by ring
      _ ≤ L₁ ^ (1 / 2 : ℝ) * L₁ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left h800_half (by positivity)
      _ = L₁ := by rw [← Real.rpow_add hL₁_pos]; norm_num
  have hL₁_half_L₂ : L₁ ^ (1 / 2 : ℝ) * L₂ ≤ (1 / 800 : ℝ) * (L₁ / L₂) := by
    have hrew : (1 / 800 : ℝ) * (L₁ / L₂) = L₁ / (800 * L₂) := by ring
    rw [hrew, le_div_iff₀ (by positivity : 0 < 800 * L₂)]
    have hmul : (L₁ ^ (1 / 2 : ℝ) * L₂) * (800 * L₂) = 800 * L₁ ^ (1 / 2 : ℝ) * L₂ ^ 2 := by ring
    linarith
  have hL₁_ge_L₂ : L₂ ≤ L₁ := by
    rw [← hL₁_exp]
    linarith [Real.add_one_le_exp L₂]
  have hL₁_ge_48000 : 48000 ≤ L₁ := by linarith
  have hC_pole_le : 3 * C_pole ≤ L₁ / L₂ := by
    have h1 : 3 * C_pole * L₂ ≤ L₂ ^ 2 := by
      calc 3 * C_pole * L₂
          ≤ L₂ * L₂ := mul_le_mul_of_nonneg_right (by linarith) hL₂_pos.le
        _ = L₂ ^ 2 := (sq L₂).symm
    have h2 : L₂ ^ 2 ≤ L₁ := by
      have hhalf_ge1 : (1 : ℝ) ≤ L₁ ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hmul : 1 * (800 * L₂ ^ 2) ≤ L₁ ^ (1 / 2 : ℝ) * (800 * L₂ ^ 2) :=
        mul_le_mul_of_nonneg_right hhalf_ge1 (by positivity)
      linarith
    exact (le_div_iff₀ hL₂_pos).mpr (h1.trans h2)
  have hγ_ge16 : 16 ≤ γ := by
    rw [← hγ_exp]
    linarith [Real.add_one_le_exp L₁]
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  -- Contradiction hypothesis
  by_contra hcontra
  have hρ_lt1 : ρ.re < 1 := by
    by_contra hge1
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge1) hρ_zero
  obtain ⟨β, hβ_def⟩ : ∃ β : ℝ, β = 1 - ρ.re := ⟨1 - ρ.re, rfl⟩
  have hβ_pos : 0 < β := by rw [hβ_def]; linarith
  have hβ_lt : β < (1 / 40000 : ℝ) * L₂ / L₁ := by rw [hβ_def]; linarith
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = (1 / 4000 : ℝ) * L₂ / L₁ := ⟨_, rfl⟩
  have hd_pos : 0 < d := by rw [hd_def]; positivity
  have hβ_lt_d10 : β < d / 10 := by
    have heq : d / 10 = (1 / 40000 : ℝ) * L₂ / L₁ := by rw [hd_def]; ring
    rw [heq]
    exact hβ_lt
  have hd_le_half : d ≤ 1 / 2 := by
    have hdiv1 : L₂ / L₁ ≤ 1 := (div_le_one hL₁_pos).mpr hL₁_ge_L₂
    have heq : d = (1 / 4000 : ℝ) * (L₂ / L₁) := by rw [hd_def]; ring
    rw [heq]
    linarith
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = ⌊L₂ / 4⌋₊ := ⟨⌊L₂ / 4⌋₊, rfl⟩
  have hk_ge50 : 50 ≤ k := by
    rw [hk_def]
    exact Nat.le_floor (by norm_num; linarith)
  have hk1 : 1 ≤ k := by omega
  have hk_le : (k : ℝ) ≤ L₂ / 4 := by
    rw [hk_def]
    exact Nat.floor_le (by positivity)
  have hk_add1_gt : L₂ / 4 < (k : ℝ) + 1 := by
    rw [hk_def]
    exact Nat.lt_floor_add_one (L₂ / 4)
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = weylEta k := ⟨weylEta k, rfl⟩
  have hR_pos : 0 < R := by rw [hR_def]; exact weylEta_pos k
  have hexp_k_le : Real.exp (((k : ℝ) + 10) ^ 4) ≤ γ - 1 := by
    have hk10 : (k : ℝ) + 10 ≤ (3 / 10 : ℝ) * L₂ := by linarith
    have hpow4 : ((k : ℝ) + 10) ^ 4 + 1 ≤ L₁ := by
      have h1 : ((k : ℝ) + 10) ^ 4 ≤ ((3 / 10 : ℝ) * L₂) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hk10 4
      have h2 : ((3 / 10 : ℝ) * L₂) ^ 4 ≤ (L₂ / 5) ^ 5 := by
        have hdiff : (L₂ / 5) ^ 5 - ((3 / 10 : ℝ) * L₂) ^ 4 =
            ((16 * L₂ - 405) / 50000) * L₂ ^ 4 := by ring
        have hnn : 0 ≤ ((16 * L₂ - 405) / 50000) * L₂ ^ 4 :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      linarith
    have hexp1 : Real.exp (((k : ℝ) + 10) ^ 4) ≤ γ / 2 := by
      have hle1 : Real.exp (((k : ℝ) + 10) ^ 4) ≤ Real.exp (L₁ - 1) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [sub_eq_add_neg, Real.exp_add, hγ_exp, Real.exp_neg] at hle1
      have hinv : (Real.exp 1)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [← one_div]
        exact one_div_le_one_div_of_le zero_lt_two h2_le_e
      calc Real.exp (((k : ℝ) + 10) ^ 4)
          ≤ γ * (Real.exp 1)⁻¹ := hle1
        _ ≤ γ * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hinv hγ_pos.le
        _ = γ / 2 := by ring
    linarith
  have hinv_R_le : 1 / R ≤ 48 * L₁ ^ (1 / 2 : ℝ) := by
    have hinv_eq : 1 / R = 48 * ((k : ℝ) + 1) * (2 : ℝ) ^ k := by
      rw [hR_def]; dsimp [weylEta]
      rw [one_div_one_div, pow_succ]
      ring
    have hk1_le_q : (k : ℝ) + 1 ≤ L₁ ^ (1 / 4 : ℝ) := by linarith
    have h2k_le_q : (2 : ℝ) ^ k ≤ L₁ ^ (1 / 4 : ℝ) := by
      calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ zero_le_two h2_le_e k
        _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (L₂ / 4) := Real.exp_le_exp.mpr hk_le
        _ = L₁ ^ (1 / 4 : ℝ) := by
            rw [Real.rpow_def_of_pos hL₁_pos, ← hL₂_def]
            congr 1; ring
    rw [hinv_eq]
    calc 48 * ((k : ℝ) + 1) * (2 : ℝ) ^ k
        = 48 * (((k : ℝ) + 1) * (2 : ℝ) ^ k) := by ring
      _ ≤ 48 * (L₁ ^ (1 / 4 : ℝ) * L₁ ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hk1_le_q h2k_le_q (by positivity) (by positivity)) (by norm_num)
      _ = 48 * L₁ ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hL₁_pos]; norm_num
  have hdb_le_R2 : d + β ≤ R / 2 := by
    have hdb_le_2d : d + β ≤ (1 / 2000 : ℝ) * (L₂ / L₁) := by
      have : d + β ≤ 2 * d := by linarith
      have hd2 : 2 * d = (1 / 2000 : ℝ) * (L₂ / L₁) := by rw [hd_def]; ring
      linarith
    have hmul : (d + β) * (1 / R) ≤ 1 / 2 := by
      have hprod_le : (L₁ ^ (1 / 2 : ℝ) * L₂) / L₁ ≤ 1 := by
        rw [div_le_one hL₁_pos]
        have h1 : (1 / 800 : ℝ) * (L₁ / L₂) ≤ L₁ := by
          have hrew : (1 / 800 : ℝ) * (L₁ / L₂) = L₁ / (800 * L₂) := by ring
          rw [hrew, div_le_iff₀ (by positivity)]
          have : L₁ * 1 ≤ L₁ * (800 * L₂) :=
            mul_le_mul_of_nonneg_left (by linarith) hL₁_pos.le
          linarith
        exact hL₁_half_L₂.trans h1
      calc (d + β) * (1 / R)
          ≤ ((1 / 2000 : ℝ) * (L₂ / L₁)) * (48 * L₁ ^ (1 / 2 : ℝ)) :=
            mul_le_mul hdb_le_2d hinv_R_le (by positivity) (by positivity)
        _ = (48 / 2000 : ℝ) * ((L₁ ^ (1 / 2 : ℝ) * L₂) / L₁) := by ring
        _ ≤ (48 / 2000 : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    have hm := mul_le_mul_of_nonneg_right hmul hR_pos.le
    have hc : (d + β) * (1 / R) * R = d + β := by field_simp [hR_pos.ne']
    rw [hc] at hm
    linarith
  have hd_def' : d = (1 / 4000 : ℝ) * Real.log (Real.log γ) / Real.log γ := by
    rw [← hL₁_def, ← hL₂_def]
    exact hd_def
  let s₁ : ℂ := ((1 + d : ℝ) : ℂ) + I * (γ : ℂ)
  let s₂ : ℂ := ((1 + d : ℝ) : ℂ) + 2 * I * (γ : ℂ)
  have hs₂_eq : s₂ = ((1 + d : ℝ) : ℂ) + I * ((2 * γ : ℝ) : ℂ) := by
    dsimp [s₂]; push_cast; ring
  have h2_bound : (-logDeriv riemannZeta s₂).re ≤ 415 * (L₁ / L₂) := by
    rw [hs₂_eq, hL₂_def, hL₁_def]
    exact (littlewood_zfr_disk_bound hk1 hγ_ge16 (by linarith : γ ≤ 2 * γ) le_rfl
      hd_def' hd_pos hd_le_half
      (by rw [← hL₁_def, ← hL₂_def]; linarith)
      (by rw [← hL₁_def]; exact hL₁_ge_48000)
      (by rw [← hL₁_def, ← hL₂_def]; exact hk_add1_gt)
      hexp_k_le
      (by rw [← hR_def, ← hL₁_def]; exact hinv_R_le)
      (by rw [← hL₁_def, ← hL₂_def]; exact hL₁_half_L₂)).1
  have hs₁_sub_ρ : s₁ - ρ = ((d + β : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [s₁, sub_re, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]
      rw [hβ_def]
      ring
    · simp only [s₁, sub_im, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, ← hγ_def]
      ring
  have hρ_mem_s₁ : ρ ∈ closedBall s₁ (weylEta k / 2) := by
    rw [← hR_def, mem_closedBall_iff_norm, norm_sub_rev, hs₁_sub_ρ, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact hdb_le_R2
  have h1_bound : (-logDeriv riemannZeta s₁).re ≤ -(1 / (d + β)) + 415 * (L₁ / L₂) := by
    have h := (littlewood_zfr_disk_bound hk1 hγ_ge16 le_rfl (by linarith : γ ≤ 2 * γ)
      hd_def' hd_pos hd_le_half
      (by rw [← hL₁_def, ← hL₂_def]; linarith)
      (by rw [← hL₁_def]; exact hL₁_ge_48000)
      (by rw [← hL₁_def, ← hL₂_def]; exact hk_add1_gt)
      hexp_k_le
      (by rw [← hR_def, ← hL₁_def]; exact hinv_R_le)
      (by rw [← hL₁_def, ← hL₂_def]; exact hL₁_half_L₂)).2 ρ hρ_mem_s₁ hρ_zero
    rw [← hL₁_def, ← hL₂_def] at h
    have hinv_re : (1 / (s₁ - ρ)).re = 1 / (d + β) := by
      rw [hs₁_sub_ρ, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    change (-logDeriv riemannZeta s₁).re ≤ -((1 / (s₁ - ρ)).re) + 415 * (L₁ / L₂) at h
    rw [hinv_re] at h
    exact h
  have h0_bound : (-logDeriv riemannZeta ((1 + d : ℝ) : ℂ)).re ≤ 1 / d + C_pole :=
    hpole d hd_pos hd_le_half
  have h341 := neg_re_logDeriv_three_four_one_nonneg (σ := 1 + d) (by linarith) γ
  change 0 ≤ 3 * (-logDeriv riemannZeta ((1 + d : ℝ) : ℂ)).re +
    4 * (-logDeriv riemannZeta s₁).re + (-logDeriv riemannZeta s₂).re at h341
  have hcomb : 0 ≤ 3 * (1 / d) - 4 * (1 / (d + β)) + 3 * C_pole + 2075 * (L₁ / L₂) := by
    linarith [h341, h0_bound, h1_bound, h2_bound]
  have hfrac_gt : (40 / 11 : ℝ) * (1 / d) < 4 * (1 / (d + β)) := by
    have hdb_lt : d + β < (11 / 10 : ℝ) * d := by linarith
    calc (40 / 11 : ℝ) * (1 / d)
        = 4 / ((11 / 10 : ℝ) * d) := by field_simp [hd_pos.ne']; ring
      _ < 4 / (d + β) := div_lt_div_of_pos_left (by norm_num) (by positivity) hdb_lt
      _ = 4 * (1 / (d + β)) := by ring
  have h1d_eq : 1 / d = 4000 * (L₁ / L₂) := by
    rw [hd_def]
    field_simp [hL₁_pos.ne', hL₂_pos.ne']
  have hdiff_neg : 3 * (1 / d) - 4 * (1 / (d + β)) < -2545 * (L₁ / L₂) := by
    calc 3 * (1 / d) - 4 * (1 / (d + β))
        < 3 * (1 / d) - (40 / 11 : ℝ) * (1 / d) := by linarith
      _ = -(7 / 11 : ℝ) * (1 / d) := by ring
      _ = -(28000 / 11 : ℝ) * (L₁ / L₂) := by rw [h1d_eq]; ring
      _ ≤ -2545 * (L₁ / L₂) := by
          have hratio_pos : 0 < L₁ / L₂ := div_pos hL₁_pos hL₂_pos
          linarith
  have hratio_pos : 0 < L₁ / L₂ := div_pos hL₁_pos hL₂_pos
  linarith [hcomb, hdiff_neg, hC_pole_le, hratio_pos]

private lemma littlewood_zero_free_region_from_fifteen :
    ∃ c_ZFR : ℝ, 0 < c_ZFR ∧
      ∀ s : ℂ, riemannZeta s = 0 → 15 ≤ |s.im| →
        s.re ≤ 1 - c_ZFR * Real.log (Real.log |s.im|) / Real.log |s.im| := by
  obtain ⟨C_pole, hC_pole, hpole⟩ := exists_neg_re_logDeriv_riemannZeta_pole_bound
  let T₀ : ℝ := Real.exp (Real.exp (200000 + 12 * C_pole))
  have hlarge := littlewood_zfr_large_height hC_pole hpole
  dsimp only at hlarge
  -- Compact box S = closedBall 0 (T₀ + 2) ∩ {z | 1/2 ≤ z.re ∧ 15 ≤ z.im}
  let S : Set ℂ := closedBall (0 : ℂ) (T₀ + 2) ∩ {z : ℂ | (1 / 2 : ℝ) ≤ z.re ∧ 15 ≤ z.im}
  have hclosed_strip : IsClosed {z : ℂ | (1 / 2 : ℝ) ≤ z.re ∧ 15 ≤ z.im} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_const Complex.continuous_im)
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : ℂ) (T₀ + 2)).inter_right hclosed_strip
  have hfin : (S ∩ riemannZetaZeros).Finite := hS_compact.inter_riemannZetaZeros_finite
  let Z_fin : Finset ℂ := hfin.toFinset
  let q : ℂ → ℝ := fun z => (1 - z.re) * Real.log z.im / Real.log (Real.log z.im)
  have hlog15 : (3 / 2 : ℝ) ≤ Real.log 15 := by
    have h8 : (2 : ℝ) ^ 3 ≤ 15 := by norm_num
    have hl := Real.log_le_log (by positivity) h8
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith [half_le_log_two]
  have hq_pos : ∀ z ∈ Z_fin, 0 < q z := by
    intro z hz
    have hz_mem : z ∈ S ∩ riemannZetaZeros := hfin.mem_toFinset.mp hz
    have hz_im15 : 15 ≤ z.im := hz_mem.1.2.2
    have hz_zero : riemannZeta z = 0 := hz_mem.2
    have hz_lt1 : z.re < 1 := by
      by_contra hge1
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge1) hz_zero
    have hlog_z : (3 / 2 : ℝ) ≤ Real.log z.im :=
      hlog15.trans (Real.log_le_log (by norm_num) hz_im15)
    have hloglog_pos : 0 < Real.log (Real.log z.im) :=
      Real.log_pos (by linarith)
    dsimp [q]
    exact div_pos (mul_pos (by linarith) (by linarith)) hloglog_pos
  let c_ZFR : ℝ :=
    if hne : Z_fin.Nonempty then min (1 / 40000) (Z_fin.inf' hne q) else (1 / 40000)
  have hc_pos : 0 < c_ZFR := by
    dsimp [c_ZFR]
    split_ifs with hne
    · refine lt_min (by norm_num) ?_
      exact (Finset.lt_inf'_iff hne).mpr fun z hz => hq_pos z hz
    · norm_num
  have hc_le : c_ZFR ≤ 1 / 40000 := by
    dsimp [c_ZFR]
    split_ifs with hne
    · exact min_le_left _ _
    · exact le_rfl
  have hpos_im : ∀ ρ : ℂ, riemannZeta ρ = 0 → 15 ≤ ρ.im →
      ρ.re ≤ 1 - c_ZFR * Real.log (Real.log ρ.im) / Real.log ρ.im := by
    intro ρ hρ_zero hρ_im
    have hlog_ρ : (3 / 2 : ℝ) ≤ Real.log ρ.im :=
      hlog15.trans (Real.log_le_log (by norm_num) hρ_im)
    have hlog_pos : 0 < Real.log ρ.im := by linarith
    have hloglog_pos : 0 < Real.log (Real.log ρ.im) := Real.log_pos (by linarith)
    by_cases hT₀ : T₀ ≤ ρ.im
    · have h1 := hlarge ρ hρ_zero hT₀
      have hratio_nn : 0 ≤ Real.log (Real.log ρ.im) / Real.log ρ.im := by positivity
      have hmul : c_ZFR * (Real.log (Real.log ρ.im) / Real.log ρ.im) ≤
          (1 / 40000 : ℝ) * (Real.log (Real.log ρ.im) / Real.log ρ.im) :=
        mul_le_mul_of_nonneg_right hc_le hratio_nn
      calc ρ.re ≤ 1 - (1 / 40000 : ℝ) * Real.log (Real.log ρ.im) / Real.log ρ.im := h1
        _ = 1 - (1 / 40000 : ℝ) * (Real.log (Real.log ρ.im) / Real.log ρ.im) := by ring
        _ ≤ 1 - c_ZFR * (Real.log (Real.log ρ.im) / Real.log ρ.im) := by linarith
        _ = 1 - c_ZFR * Real.log (Real.log ρ.im) / Real.log ρ.im := by ring
    · by_cases hre_half : ρ.re < 1 / 2
      · have hloglog_le : Real.log (Real.log ρ.im) ≤ Real.log ρ.im := by
          have h := Real.add_one_le_exp (Real.log (Real.log ρ.im))
          rw [Real.exp_log hlog_pos] at h
          linarith
        have hdiv_le1 : Real.log (Real.log ρ.im) / Real.log ρ.im ≤ 1 :=
          (div_le_one hlog_pos).mpr hloglog_le
        have hprod_le : c_ZFR * Real.log (Real.log ρ.im) / Real.log ρ.im ≤ 1 / 40000 := by
          calc c_ZFR * Real.log (Real.log ρ.im) / Real.log ρ.im
              = c_ZFR * (Real.log (Real.log ρ.im) / Real.log ρ.im) := by ring
            _ ≤ (1 / 40000 : ℝ) * 1 :=
                mul_le_mul hc_le hdiv_le1 (by positivity) (by norm_num)
            _ = 1 / 40000 := mul_one _
        linarith
      · have hρ_re_lo : (1 / 2 : ℝ) ≤ ρ.re := not_lt.mp hre_half
        have hρ_re_hi : ρ.re < 1 := by
          by_contra hge1
          exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge1) hρ_zero
        have hρ_norm : ‖ρ‖ ≤ T₀ + 2 := by
          have h1 := Complex.norm_le_abs_re_add_abs_im ρ
          rw [abs_of_pos (by linarith : 0 < ρ.re), abs_of_pos (by linarith : 0 < ρ.im)] at h1
          linarith
        have hρ_in_S : ρ ∈ S := by
          refine ⟨?_, hρ_re_lo, hρ_im⟩
          rw [mem_closedBall_zero_iff]
          exact hρ_norm
        have hρ_in_Z : ρ ∈ Z_fin := hfin.mem_toFinset.mpr ⟨hρ_in_S, hρ_zero⟩
        have hc_le_q : c_ZFR ≤ q ρ := by
          dsimp [c_ZFR]
          split_ifs with hne
          · exact (min_le_right _ _).trans (Finset.inf'_le q hρ_in_Z)
          · exact False.elim (hne ⟨ρ, hρ_in_Z⟩)
        dsimp [q] at hc_le_q
        have hmul1 := (le_div_iff₀ hloglog_pos).mp hc_le_q
        have hmul2 : c_ZFR * Real.log (Real.log ρ.im) / Real.log ρ.im ≤ 1 - ρ.re :=
          (div_le_iff₀ hlog_pos).mpr hmul1
        linarith
  refine ⟨c_ZFR, hc_pos, ?_⟩
  intro s hs_zero hs_im
  rcases le_or_gt 0 s.im with hnn | hneg
  · rw [abs_of_nonneg hnn] at hs_im ⊢
    exact hpos_im s hs_zero hs_im
  · rw [abs_of_neg hneg] at hs_im ⊢
    have hconj_zero : riemannZeta (conj s) = 0 := by
      rw [riemannZeta_conj, hs_zero, map_zero]
    have hconj_im : (conj s).im = -s.im := Complex.conj_im s
    have hconj_re : (conj s).re = s.re := Complex.conj_re s
    have h := hpos_im (conj s) hconj_zero (by rw [hconj_im]; exact hs_im)
    rw [hconj_re, hconj_im] at h
    exact h

/-- **Littlewood's `(log log |t|) / log |t|` Zero-Free Region (`littlewood_zero_free_region`):**
There exists an absolute constant `c_ZFR > 0` such that every zero `s` of `riemannZeta` with
`16 ≤ |s.im|` satisfies
`s.re ≤ 1 - c_ZFR * Real.log (Real.log |s.im|) / Real.log |s.im|`. -/
theorem littlewood_zero_free_region :
    ∃ c_ZFR : ℝ, 0 < c_ZFR ∧
      ∀ s : ℂ, riemannZeta s = 0 → 16 ≤ |s.im| →
        s.re ≤ 1 - c_ZFR * Real.log (Real.log |s.im|) / Real.log |s.im| := by
  obtain ⟨c_ZFR, hc_pos, hZFR⟩ := littlewood_zero_free_region_from_fifteen
  exact ⟨c_ZFR, hc_pos, fun s hs ht => hZFR s hs (le_trans (by norm_num) ht)⟩

/-- **Borel–Carathéodory `ζ'/ζ` Bound in Littlewood's Zero-Free Region (`littlewood_zfr_logDeriv_bound`):**
There exist constants `c_sub > 0` and `C_ld > 0` such that uniformly for `16 ≤ |s.im|` and
`1 - c_sub * log (log |s.im|) / log |s.im| ≤ s.re ≤ 2`,
`‖logDeriv riemannZeta s‖ ≤ C_ld * (Real.log |s.im|) ^ 2 / Real.log (Real.log |s.im|)`. -/
theorem littlewood_zfr_logDeriv_bound :
    ∃ (c_sub : ℝ) (C_ld : ℝ), 0 < c_sub ∧ 0 < C_ld ∧
      ∀ s : ℂ, 16 ≤ |s.im| →
        1 - c_sub * Real.log (Real.log |s.im|) / Real.log |s.im| ≤ s.re →
        s.re ≤ 2 →
          ‖logDeriv riemannZeta s‖ ≤
            C_ld * (Real.log |s.im|) ^ 2 / Real.log (Real.log |s.im|) := by
  obtain ⟨c_ZFR, hc_pos, hZFR⟩ := littlewood_zero_free_region_from_fifteen
  let c_sub : ℝ := min (1 / 16) (c_ZFR / 8)
  have hc_sub_pos : 0 < c_sub := lt_min (by norm_num) (by positivity)
  have hc_sub_le16 : c_sub ≤ 1 / 16 := min_le_left _ _
  have hc_sub_le8 : c_sub ≤ c_ZFR / 8 := min_le_right _ _
  let C_ld : ℝ := 4500 * (1 / c_sub + 1)
  have hC_ld_pos : 0 < C_ld := by dsimp [C_ld]; positivity
  refine ⟨c_sub, C_ld, hc_sub_pos, hC_ld_pos, ?_⟩
  intro s ht hσ_lo hσ_hi
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = |s.im| := ⟨|s.im|, rfl⟩
  rw [← hT_def] at ht hσ_lo ⊢
  have hT_pos : 0 < T := by linarith
  have hlogT_ge2 : (2 : ℝ) ≤ Real.log T := by
    have h16 : (2 : ℝ) ^ 4 ≤ T := by norm_num; exact ht
    have h1 := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [half_le_log_two]
  have hlogT_pos : 0 < Real.log T := by linarith
  have hloglogT_pos : 0 < Real.log (Real.log T) := Real.log_pos (by linarith)
  have hloglog_le_log : Real.log (Real.log T) ≤ Real.log T := by
    have h := Real.add_one_le_exp (Real.log (Real.log T))
    rw [Real.exp_log hlogT_pos] at h
    linarith
  have hratio_le1 : Real.log (Real.log T) / Real.log T ≤ 1 :=
    (div_le_one hlogT_pos).mpr hloglog_le_log
  have hσ_1516 : 15 / 16 ≤ s.re := by
    have hprod_le : c_sub * Real.log (Real.log T) / Real.log T ≤ 1 / 16 := by
      calc c_sub * Real.log (Real.log T) / Real.log T
          = c_sub * (Real.log (Real.log T) / Real.log T) := by ring
        _ ≤ (1 / 16 : ℝ) * 1 :=
            mul_le_mul hc_sub_le16 hratio_le1 (by positivity) (by norm_num)
        _ = 1 / 16 := mul_one _
    linarith
  let d : ℝ := c_sub * Real.log (Real.log T) / Real.log T
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hdist : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im - s.im| ≤ 1 → d ≤ ‖s - ρ‖ := by
    intro ρ hρ0 hρ_im
    have hρ_lo15 : 15 ≤ |ρ.im| := by
      have h1 : |s.im| - |ρ.im| ≤ |s.im - ρ.im| := abs_sub_abs_le_abs_sub s.im ρ.im
      rw [abs_sub_comm, ← hT_def] at h1
      linarith
    have hρ_hi : |ρ.im| ≤ T ^ 2 := by
      have h1 : |ρ.im| - |s.im| ≤ |ρ.im - s.im| := abs_sub_abs_le_abs_sub ρ.im s.im
      rw [← hT_def] at h1
      have h2 : T + 1 ≤ T ^ 2 := by nlinarith
      linarith
    have hlog_ρ_hi : Real.log |ρ.im| ≤ 2 * Real.log T := by
      have h1 := Real.log_le_log (by linarith) hρ_hi
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    have hρ_lo_rpow : T ^ (3 / 4 : ℝ) ≤ |ρ.im| := by
      have hT_14_ge2 : (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
        calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
              rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
          _ ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) ht (by norm_num)
      have hT_split : T = T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hT_pos]
        norm_num
      have hhalf_ge : T ^ (3 / 4 : ℝ) ≤ T / 2 := by
        have hm := mul_le_mul_of_nonneg_left hT_14_ge2 (Real.rpow_pos_of_pos hT_pos (3 / 4 : ℝ)).le
        linarith
      have h1 : |s.im| - |ρ.im| ≤ |s.im - ρ.im| := abs_sub_abs_le_abs_sub s.im ρ.im
      rw [abs_sub_comm, ← hT_def] at h1
      linarith
    have hlog_ρ_lo : (Real.log T) ^ (1 / 2 : ℝ) ≤ Real.log |ρ.im| := by
      have h1 : (3 / 4 : ℝ) * Real.log T ≤ Real.log |ρ.im| := by
        have hl := Real.log_le_log (Real.rpow_pos_of_pos hT_pos _) hρ_lo_rpow
        rw [Real.log_rpow hT_pos] at hl
        exact hl
      have h2 : (Real.log T) ^ (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) * Real.log T := by
        have hsq : ((Real.log T) ^ (1 / 2 : ℝ)) ^ 2 ≤ ((3 / 4 : ℝ) * Real.log T) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogT_pos.le]
          norm_num
          nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      exact h2.trans h1
    have hloglog_ρ_lo : (1 / 2 : ℝ) * Real.log (Real.log T) ≤ Real.log (Real.log |ρ.im|) := by
      have hl := Real.log_le_log (Real.rpow_pos_of_pos hlogT_pos _) hlog_ρ_lo
      rw [Real.log_rpow hlogT_pos] at hl
      exact hl
    have hlog_ρ_pos : 0 < Real.log |ρ.im| :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hlogT_pos _) hlog_ρ_lo
    have hratio_ρ : (1 / 4 : ℝ) * (Real.log (Real.log T) / Real.log T) ≤
        Real.log (Real.log |ρ.im|) / Real.log |ρ.im| := by
      calc (1 / 4 : ℝ) * (Real.log (Real.log T) / Real.log T)
          = ((1 / 2 : ℝ) * Real.log (Real.log T)) / (2 * Real.log T) := by ring
        _ ≤ Real.log (Real.log |ρ.im|) / Real.log |ρ.im| :=
            div_le_div₀ (Real.log_nonneg (by linarith [Real.one_le_rpow (by linarith : 1 ≤ Real.log T) (by norm_num : (0 : ℝ) ≤ 1 / 2)]))
              hloglog_ρ_lo hlog_ρ_pos hlog_ρ_hi
    have hρ_re_hi := hZFR ρ hρ0 hρ_lo15
    have hgap : d ≤ s.re - ρ.re := by
      have h1 : 2 * d ≤ c_ZFR * (Real.log (Real.log |ρ.im|) / Real.log |ρ.im|) := by
        calc 2 * d = (2 * c_sub) * (Real.log (Real.log T) / Real.log T) := by dsimp [d]; ring
          _ ≤ (c_ZFR / 4) * (Real.log (Real.log T) / Real.log T) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = c_ZFR * ((1 / 4 : ℝ) * (Real.log (Real.log T) / Real.log T)) := by ring
          _ ≤ c_ZFR * (Real.log (Real.log |ρ.im|) / Real.log |ρ.im|) :=
              mul_le_mul_of_nonneg_left hratio_ρ hc_pos.le
      have h2 : ρ.re ≤ 1 - 2 * d := by
        calc ρ.re ≤ 1 - c_ZFR * Real.log (Real.log |ρ.im|) / Real.log |ρ.im| := hρ_re_hi
          _ = 1 - c_ZFR * (Real.log (Real.log |ρ.im|) / Real.log |ρ.im|) := by ring
          _ ≤ 1 - 2 * d := by linarith
      have h3 : 1 - d ≤ s.re := hσ_lo
      linarith
    calc d ≤ s.re - ρ.re := hgap
      _ ≤ |s.re - ρ.re| := le_abs_self _
      _ = |(s - ρ).re| := by simp
      _ ≤ ‖s - ρ‖ := Complex.abs_re_le_norm (s - ρ)
  have hbase := norm_logDeriv_riemannZeta_le_of_dist_zeros hσ_1516 hσ_hi
    (by rw [← hT_def]; exact ht) hd_pos hdist
  rw [← hT_def] at hbase
  have h1d_add1 : 1 / d + 1 ≤ (1 / c_sub + 1) * (Real.log T / Real.log (Real.log T)) := by
    have h1d_eq : 1 / d = (1 / c_sub) * (Real.log T / Real.log (Real.log T)) := by
      dsimp [d]
      field_simp [hc_sub_pos.ne', hlogT_pos.ne', hloglogT_pos.ne']
    have h1_le : (1 : ℝ) ≤ Real.log T / Real.log (Real.log T) :=
      (one_le_div hloglogT_pos).mpr hloglog_le_log
    rw [h1d_eq]
    linarith
  calc ‖logDeriv riemannZeta s‖
      ≤ 4500 * Real.log T * (1 / d + 1) := hbase
    _ ≤ 4500 * Real.log T * ((1 / c_sub + 1) * (Real.log T / Real.log (Real.log T))) :=
        mul_le_mul_of_nonneg_left h1d_add1 (by positivity)
    _ = C_ld * (Real.log T) ^ 2 / Real.log (Real.log T) := by
        dsimp [C_ld]
        ring

end Erdos381
