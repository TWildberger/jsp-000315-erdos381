module

public import Erdos381.HoheiselZFR
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Carlson's $L^2$ Zero-Density Estimate and Zero-Avoiding Contour Bounds for `ζ' / ζ`

This module establishes Sub-block B of Hoheisel's Short-Interval Prime Theorem:

1. **Fourth-Order Euler–Maclaurin Continuation of `riemannZeta` and `riemannZeta₁` on `-3 < s.re`:**
   Explicit integral continuation `riemannZeta_eulerMaclaurin_order4` yielding uniform polynomial
   growth bounds on `-11 / 4 ≤ s.re ≤ 8` without Gamma/Stirling machinery.
2. **Local Zero Count & Zero-Avoiding Horizontal/Vertical Cuts (`[1 / 2, 2]`):**
   `unit_box_riemannZetaZeros_ncard_le`, `exists_horizontal_cut_logDeriv_bound`, and
   `exists_vertical_half_line_logDeriv_bound`.
3. **Carlson's $L^2$ Zero-Density Theorem (`carlson_zero_density`):**
   `N(σ, T) ≤ C_Carl * T ^ (4 * (1 - σ)) * (log T) ^ A_Carl` uniformly for `5 / 8 ≤ σ ≤ 1` and
   `16 ≤ T`, proved via the Gaussian-weighted rectangle Cauchy formula with Möbius mollifier
   `M_X(w) = ∑_{k ≤ X} μ(k) k ^ (-w)`, Hardy–Littlewood's `Re(s) = 1 / 2` mean-square bound,
   and `Re(s) = 1 + 1 / log T` fourth-divisor-power mean-square estimation.
-/

@[expose] public noncomputable section

open Complex Finset Filter MeasureTheory Metric Real Set
open scoped Topology ComplexConjugate Interval

namespace Erdos381

/-!
## 1. Fourth-Order Euler–Maclaurin Continuation of `riemannZeta` on `-3 < s.re`
-/

/-- The `4`-th Bernoulli-type kernel `(u ^ 2 * (u - 1) ^ 2) / 24` on `[0, 1]`. -/
def bernoulliKernel4 (u : ℝ) : ℝ :=
  u ^ 2 * (u - 1) ^ 2 / 24

private lemma abs_bernoulliKernel4_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |bernoulliKernel4 u| ≤ 1 := by
  have hnn : 0 ≤ bernoulliKernel4 u := by
    unfold bernoulliKernel4
    positivity
  rw [abs_of_nonneg hnn]
  unfold bernoulliKernel4
  have h1 : u ^ 2 ≤ 1 := by nlinarith
  have h2 : (u - 1) ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- The `n`-th fourth-order Euler–Maclaurin remainder integral
`∫ x in n..(n + 1), bernoulliKernel4 (x - n) * x ^ (-(s + 4))`. -/
def zetaEM4Term (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ),
    ((bernoulliKernel4 (x - (n : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 4))

/-- The fourth-order Euler–Maclaurin tail `∑' k : ℕ, zetaEM4Term (1 + k) s`. -/
def zetaEM4Tail (s : ℂ) : ℂ :=
  ∑' k : ℕ, zetaEM4Term (1 + k) s

private lemma hasDerivAt_cpow_neg_add_four {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-(w + 4)))
      (-(Complex.log (x : ℂ)) * (x : ℂ) ^ (-(s + 4))) s := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1 : HasDerivAt (fun w : ℂ => -(w + 4)) (-1) s :=
    ((hasDerivAt_id s).add_const (4 : ℂ)).fun_neg
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.const_cpow (Or.inl hx0)

/-- Each fourth-order Euler–Maclaurin integral `zetaEM4Term n` (`1 ≤ n`) is entire. -/
theorem differentiable_zetaEM4Term {n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℂ (zetaEM4Term n) := by
  intro s₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let F : ℂ → ℝ → ℂ := fun s x =>
    ((bernoulliKernel4 (x - (n : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 4))
  let F' : ℂ → ℝ → ℂ := fun s x =>
    ((bernoulliKernel4 (x - (n : ℝ)) : ℝ) : ℂ) *
      (-(Complex.log (x : ℂ)) * (x : ℂ) ^ (-(s + 4)))
  let B : ℝ := (Real.log ((n : ℝ) + 1) + 1) * ((n : ℝ) + 1) ^ (|s₀.re| + 5)
  have huIoc : ∀ x ∈ Ι (n : ℝ) ((n : ℝ) + 1), (n : ℝ) < x ∧ x ≤ (n : ℝ) + 1 := by
    intro x hx
    rwa [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hx
  have hsub_uIoc : Ι (n : ℝ) ((n : ℝ) + 1) ⊆ Icc (n : ℝ) ((n : ℝ) + 1) := by
    rw [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)]
    exact Ioc_subset_Icc_self
  have hcont_kern : Continuous (fun x : ℝ => ((bernoulliKernel4 (x - (n : ℝ)) : ℝ) : ℂ)) := by
    unfold bernoulliKernel4
    fun_prop
  have hcontF : ∀ s : ℂ, ContinuousOn (F s) (Icc (n : ℝ) ((n : ℝ) + 1)) := by
    intro s
    refine ContinuousOn.mul hcont_kern.continuousOn ?_
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    exact (Complex.continuousAt_ofReal_cpow_const x (-(s + 4))
      (Or.inr hx_pos.ne')).continuousWithinAt
  have hcontF' : ContinuousOn (F' s₀) (Icc (n : ℝ) ((n : ℝ) + 1)) := by
    refine ContinuousOn.mul hcont_kern.continuousOn (ContinuousOn.mul ?_ ?_)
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
      exact (Complex.continuousAt_ofReal_cpow_const x (-(s₀ + 4))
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
      have hsub : ‖((bernoulliKernel4 (x - (n : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_bernoulliKernel4_le_one (by linarith) (by linarith)
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) + 1 := by
        have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
        linarith
      have hlog : ‖-(Complex.log (x : ℂ))‖ ≤ Real.log ((n : ℝ) + 1) + 1 := by
        rw [norm_neg, ← Complex.ofReal_log hx_pos.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hx_ge_one)]
        linarith [Real.log_le_log hx_pos hx2]
      have hpow : ‖(x : ℂ) ^ (-(s + 4))‖ ≤ ((n : ℝ) + 1) ^ (|s₀.re| + 5) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        have hs_re : (-(s + 4)).re ≤ |s₀.re| + 5 := by
          have hdist : |s.re - s₀.re| < 1 :=
            (Complex.abs_re_le_norm (s - s₀)).trans_lt (mem_ball_iff_norm.mp hs)
          have hre4 : (-(s + 4)).re = -s.re - 4 := by
            simp only [neg_re, add_re]
            norm_num
            ring
          rw [hre4]
          linarith [abs_lt.mp hdist, neg_abs_le s₀.re]
        calc x ^ (-(s + 4)).re
            ≤ x ^ (|s₀.re| + 5) := Real.rpow_le_rpow_of_exponent_le hx_ge_one hs_re
          _ ≤ ((n : ℝ) + 1) ^ (|s₀.re| + 5) :=
              Real.rpow_le_rpow hx_pos.le hx2 (by positivity)
      calc ‖F' s x‖
          = ‖((bernoulliKernel4 (x - (n : ℝ)) : ℝ) : ℂ)‖ *
              (‖-(Complex.log (x : ℂ))‖ * ‖(x : ℂ) ^ (-(s + 4))‖) := by
            simp only [F', norm_mul]
        _ ≤ 1 * ((Real.log ((n : ℝ) + 1) + 1) * ((n : ℝ) + 1) ^ (|s₀.re| + 5)) :=
            mul_le_mul hsub (mul_le_mul hlog hpow (norm_nonneg _) hlog_nn) (by positivity) zero_le_one
        _ = B := one_mul _)
    intervalIntegrable_const
    (Eventually.of_forall fun x hx s _ => by
      obtain ⟨hx1, _⟩ := huIoc x hx
      exact (hasDerivAt_cpow_neg_add_four (lt_trans hn_pos hx1) s).const_mul _)
  exact hderiv.2.differentiableAt

/-- Uniform telescoping domination of `zetaEM4Term n s` for `-3 < σ ≤ s.re` and `1 ≤ n`. -/
theorem norm_zetaEM4Term_le_of_re_ge {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : -3 < σ)
    {s : ℂ} (hs : σ ≤ s.re) :
    ‖zetaEM4Term n s‖ ≤ ((n : ℝ) ^ (-(σ + 3)) - ((n : ℝ) + 1) ^ (-(σ + 3))) / (σ + 3) := by
  have hσ3 : 0 < σ + 3 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h0 : (0 : ℝ) ∉ Set.uIcc (n : ℝ) ((n : ℝ) + 1) := notMem_uIcc_of_lt hn_pos (by linarith)
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(σ + 4))) volume (n : ℝ) ((n : ℝ) + 1) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have hbound : ∀ᵐ x : ℝ ∂volume, x ∈ Ioc (n : ℝ) ((n : ℝ) + 1) →
      ‖((bernoulliKernel4 (x - (n : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 4))‖ ≤ x ^ (-(σ + 4)) := by
    refine Eventually.of_forall fun x hx => ?_
    have hx_pos : 0 < x := lt_trans hn_pos hx.1
    have hx_ge_one : 1 ≤ x := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [hx.1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hsub : |bernoulliKernel4 (x - (n : ℝ))| ≤ 1 :=
      abs_bernoulliKernel4_le_one (by linarith [hx.1]) (by linarith [hx.2])
    have hexp : (-(s + 4)).re ≤ -(σ + 4) := by
      have hre4 : (-(s + 4)).re = -s.re - 4 := by
        simp only [neg_re, add_re]
        norm_num
        ring
      rw [hre4]
      linarith
    calc |bernoulliKernel4 (x - (n : ℝ))| * x ^ (-(s + 4)).re
        ≤ 1 * x ^ (-(σ + 4)) :=
          mul_le_mul hsub (Real.rpow_le_rpow_of_exponent_le hx_ge_one hexp)
            (Real.rpow_nonneg hx_pos.le _) zero_le_one
      _ = x ^ (-(σ + 4)) := one_mul _
  calc ‖zetaEM4Term n s‖
      ≤ ∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), x ^ (-(σ + 4)) :=
        intervalIntegral.norm_integral_le_of_norm_le hle hbound hint
    _ = (((n : ℝ) + 1) ^ (-(σ + 4) + 1) - (n : ℝ) ^ (-(σ + 4) + 1)) / (-(σ + 4) + 1) :=
        integral_rpow (Or.inr ⟨by linarith, h0⟩)
    _ = ((n : ℝ) ^ (-(σ + 3)) - ((n : ℝ) + 1) ^ (-(σ + 3))) / (σ + 3) := by
        have h1 : -(σ + 4) + 1 = -(σ + 3) := by ring
        rw [h1]
        field_simp [hσ3.ne']
        ring

private lemma hasSum_telescoping_rpow_sub_one {τ : ℝ} (hτ : 0 < τ) :
    HasSum (fun k : ℕ => (((1 + k : ℕ) : ℝ) ^ (-τ) - (((1 + k : ℕ) : ℝ) + 1) ^ (-τ)) / τ)
      (1 / τ) := by
  have hnonneg : ∀ k : ℕ,
      0 ≤ (((1 + k : ℕ) : ℝ) ^ (-τ) - (((1 + k : ℕ) : ℝ) + 1) ^ (-τ)) / τ := by
    intro k
    refine div_nonneg (sub_nonneg.mpr ?_) hτ.le
    have hpos : (0 : ℝ) < ((1 + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < 1 + k by omega)
    exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ K : ℕ,
      (∑ k ∈ Finset.range K,
        ((((1 + k : ℕ) : ℝ) ^ (-τ) - (((1 + k : ℕ) : ℝ) + 1) ^ (-τ)) / τ)) =
      (1 - ((1 + K : ℕ) : ℝ) ^ (-τ)) / τ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : (((1 + K : ℕ) : ℝ) + 1) = ((1 + (K + 1) : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      ring
  simp_rw [hsum]
  have htend : Tendsto (fun K : ℕ => ((1 + K : ℕ) : ℝ) ^ (-τ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-τ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hτ
    have h2 : Tendsto (fun K : ℕ => ((1 + K : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_add] using
        tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    exact h1.comp h2
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub htend).div_const τ
  simpa [sub_zero] using hlim

/-- `zetaEM4Tail` is holomorphic on the half-plane `{s : ℂ | -3 < s.re}`. -/
theorem differentiableOn_zetaEM4Tail :
    DifferentiableOn ℂ zetaEM4Tail {s : ℂ | -3 < s.re} := by
  intro s₀ hs₀
  have hs₀_gt : -3 < s₀.re := hs₀
  let σ₀ : ℝ := (s₀.re - 3) / 2
  have hσ₀ : -3 < σ₀ := by dsimp [σ₀]; linarith
  have hτ₀ : 0 < σ₀ + 3 := by linarith
  let U : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_mem : s₀ ∈ U := by
    change σ₀ < s₀.re
    dsimp [σ₀]
    linarith
  have hdiffU : DifferentiableOn ℂ zetaEM4Tail U := by
    refine differentiableOn_tsum_of_summable_norm
      (hasSum_telescoping_rpow_sub_one hτ₀).summable
      (fun k => (differentiable_zetaEM4Term (by omega : 1 ≤ 1 + k)).differentiableOn)
      hU_open (fun k w hw => norm_zetaEM4Term_le_of_re_ge (by omega) hσ₀ (le_of_lt hw))
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀_mem)).differentiableWithinAt

/-- Global norm bound on `zetaEM4Tail`: for `-3 < s.re`, `‖zetaEM4Tail s‖ ≤ 1 / (s.re + 3)`. -/
theorem norm_zetaEM4Tail_le {s : ℂ} (hs : -3 < s.re) :
    ‖zetaEM4Tail s‖ ≤ 1 / (s.re + 3) := by
  have hτ : 0 < s.re + 3 := by linarith
  have htsum := hasSum_telescoping_rpow_sub_one hτ
  have hnorm_le : ∀ k : ℕ,
      ‖zetaEM4Term (1 + k) s‖ ≤
        ((((1 + k : ℕ) : ℝ) ^ (-(s.re + 3)) - (((1 + k : ℕ) : ℝ) + 1) ^ (-(s.re + 3))) /
          (s.re + 3)) :=
    fun k => norm_zetaEM4Term_le_of_re_ge (by omega) hs le_rfl
  have hsum_norm : Summable (fun k : ℕ => ‖zetaEM4Term (1 + k) s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le htsum.summable
  calc ‖zetaEM4Tail s‖
      ≤ ∑' k : ℕ, ‖zetaEM4Term (1 + k) s‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, ((((1 + k : ℕ) : ℝ) ^ (-(s.re + 3)) -
          (((1 + k : ℕ) : ℝ) + 1) ^ (-(s.re + 3))) / (s.re + 3)) :=
        hsum_norm.tsum_le_tsum hnorm_le htsum.summable
    _ = 1 / (s.re + 3) := htsum.tsum_eq

private def bernoulliQ2 (u : ℝ) : ℝ :=
  u * (u - 1) / 2

private def bernoulliP3 (u : ℝ) : ℝ :=
  u * (u - 1) * (2 * u - 1) / 12

private def em4Antideriv (n : ℕ) (r x : ℝ) : ℝ :=
  bernoulliQ2 (x - (n : ℝ)) * x ^ (-(r + 1)) +
    (r + 1) * bernoulliP3 (x - (n : ℝ)) * x ^ (-(r + 2)) +
    ((r + 1) * (r + 2)) * bernoulliKernel4 (x - (n : ℝ)) * x ^ (-(r + 3)) -
    (1 / (2 * r)) * x ^ (-r) + (1 / 12) * x ^ (-(r + 1))

private lemma hasDerivAt_bernoulliQ2 (c x : ℝ) :
    HasDerivAt (fun y : ℝ => bernoulliQ2 (y - c)) ((x - c) - 1 / 2) x := by
  unfold bernoulliQ2
  have hu : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
  have h1 : HasDerivAt (fun y : ℝ => (y - c) * ((y - c) - 1) / 2)
      ((1 * ((x - c) - 1) + (x - c) * 1) / 2) x :=
    (hu.mul (hu.sub_const 1)).div_const 2
  convert h1 using 1
  ring

private lemma hasDerivAt_bernoulliP3 (c x : ℝ) :
    HasDerivAt (fun y : ℝ => bernoulliP3 (y - c)) (bernoulliQ2 (x - c) + 1 / 12) x := by
  unfold bernoulliP3
  have hu : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
  have h2u : HasDerivAt (fun y : ℝ => 2 * (y - c) - 1) (2 * 1) x :=
    (hu.const_mul 2).sub_const 1
  have h1 : HasDerivAt (fun y : ℝ => (y - c) * ((y - c) - 1) * (2 * (y - c) - 1) / 12)
      (((1 * ((x - c) - 1) + (x - c) * 1) * (2 * (x - c) - 1) +
        (x - c) * ((x - c) - 1) * (2 * 1)) / 12) x :=
    ((hu.mul (hu.sub_const 1)).mul h2u).div_const 12
  convert h1 using 1
  unfold bernoulliQ2
  ring

private lemma hasDerivAt_bernoulliKernel4 (c x : ℝ) :
    HasDerivAt (fun y : ℝ => bernoulliKernel4 (y - c)) (bernoulliP3 (x - c)) x := by
  unfold bernoulliKernel4
  have hu : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
  have hu2 : HasDerivAt (fun y : ℝ => (y - c) ^ 2) (2 * (x - c) ^ 1 * 1) x := hu.pow 2
  have hum2 : HasDerivAt (fun y : ℝ => ((y - c) - 1) ^ 2) (2 * ((x - c) - 1) ^ 1 * 1) x :=
    (hu.sub_const 1).pow 2
  have h1 : HasDerivAt (fun y : ℝ => (y - c) ^ 2 * ((y - c) - 1) ^ 2 / 24)
      (((2 * (x - c) ^ 1 * 1) * ((x - c) - 1) ^ 2 +
        (x - c) ^ 2 * (2 * ((x - c) - 1) ^ 1 * 1)) / 24) x :=
    (hu2.mul hum2).div_const 24
  convert h1 using 1
  unfold bernoulliP3
  ring

private lemma hasDerivAt_em4Antideriv (n : ℕ) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (em4Antideriv n r)
      ((x - (n : ℝ)) * x ^ (-(r + 1)) -
        ((r + 1) * (r + 2) * (r + 3)) *
          (bernoulliKernel4 (x - (n : ℝ)) * x ^ (-(r + 4)))) x := by
  have hr0 : r ≠ 0 := hr.ne'
  have hp0 := Real.hasDerivAt_rpow_const (x := x) (p := -r) (Or.inl hx.ne')
  rw [show -r - 1 = -(r + 1) by ring] at hp0
  have hp1 := Real.hasDerivAt_rpow_const (x := x) (p := -(r + 1)) (Or.inl hx.ne')
  rw [show -(r + 1) - 1 = -(r + 2) by ring] at hp1
  have hp2 := Real.hasDerivAt_rpow_const (x := x) (p := -(r + 2)) (Or.inl hx.ne')
  rw [show -(r + 2) - 1 = -(r + 3) by ring] at hp2
  have hp3 := Real.hasDerivAt_rpow_const (x := x) (p := -(r + 3)) (Or.inl hx.ne')
  rw [show -(r + 3) - 1 = -(r + 4) by ring] at hp3
  have ht1 := (hasDerivAt_bernoulliQ2 (n : ℝ) x).mul hp1
  have ht2 := ((hasDerivAt_bernoulliP3 (n : ℝ) x).const_mul (r + 1)).mul hp2
  have ht3 := ((hasDerivAt_bernoulliKernel4 (n : ℝ) x).const_mul ((r + 1) * (r + 2))).mul hp3
  have ht4 := hp0.const_mul (1 / (2 * r))
  have ht5 := hp1.const_mul (1 / 12 : ℝ)
  have hall := (((ht1.add ht2).add ht3).sub ht4).add ht5
  have hall' : HasDerivAt (em4Antideriv n r) _ x :=
    hall.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  refine hall'.congr_deriv ?_
  have hrc : (1 / (2 * r)) * (-r * x ^ (-(r + 1))) = -(1 / 2 : ℝ) * x ^ (-(r + 1)) := by
    field_simp [hr0]
  rw [hrc]
  ring

private lemma real_zetaEMTerm_eq_em4Term {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), (x - (n : ℝ)) * x ^ (-(r + 1))) -
      ((r + 1) * (r + 2) * (r + 3)) *
        (∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), bernoulliKernel4 (x - (n : ℝ)) * x ^ (-(r + 4))) =
    (1 / (2 * r)) * ((n : ℝ) ^ (-r) - ((n : ℝ) + 1) ^ (-r)) -
      (1 / 12) * ((n : ℝ) ^ (-(r + 1)) - ((n : ℝ) + 1) ^ (-(r + 1))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have huIcc_pos : ∀ x ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1), 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact lt_of_lt_of_le hn_pos hx.1
  have hcont1 : ContinuousOn (fun x : ℝ => (x - (n : ℝ)) * x ^ (-(r + 1)))
      (Set.uIcc (n : ℝ) ((n : ℝ) + 1)) := by
    refine (continuousOn_id.sub continuousOn_const).mul ?_
    intro x hx
    exact (Real.continuousAt_rpow_const x (-(r + 1))
      (Or.inl (huIcc_pos x hx).ne')).continuousWithinAt
  have hcont2 : ContinuousOn
      (fun x : ℝ => bernoulliKernel4 (x - (n : ℝ)) * x ^ (-(r + 4)))
      (Set.uIcc (n : ℝ) ((n : ℝ) + 1)) := by
    have hk : Continuous (fun x : ℝ => bernoulliKernel4 (x - (n : ℝ))) := by
      unfold bernoulliKernel4
      fun_prop
    refine hk.continuousOn.mul ?_
    intro x hx
    exact (Real.continuousAt_rpow_const x (-(r + 4))
      (Or.inl (huIcc_pos x hx).ne')).continuousWithinAt
  have hint1 : IntervalIntegrable (fun x : ℝ => (x - (n : ℝ)) * x ^ (-(r + 1)))
      volume (n : ℝ) ((n : ℝ) + 1) := hcont1.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ => bernoulliKernel4 (x - (n : ℝ)) * x ^ (-(r + 4)))
      volume (n : ℝ) ((n : ℝ) + 1) := hcont2.intervalIntegrable
  let c3 : ℝ := (r + 1) * (r + 2) * (r + 3)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := em4Antideriv n r)
    (f' := fun x : ℝ => (x - (n : ℝ)) * x ^ (-(r + 1)) -
      c3 * (bernoulliKernel4 (x - (n : ℝ)) * x ^ (-(r + 4))))
    (a := (n : ℝ)) (b := (n : ℝ) + 1)
    (fun x hx => hasDerivAt_em4Antideriv n hr (huIcc_pos x hx))
    (hint1.sub (hint2.const_mul c3))
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul c3),
    intervalIntegral.integral_const_mul] at hftc
  dsimp [c3] at hftc
  rw [hftc]
  have hQ0 : bernoulliQ2 0 = 0 := by simp [bernoulliQ2]
  have hQ1 : bernoulliQ2 1 = 0 := by simp [bernoulliQ2]
  have hP0 : bernoulliP3 0 = 0 := by simp [bernoulliP3]
  have hP1 : bernoulliP3 1 = 0 := by simp [bernoulliP3]
  have hK0 : bernoulliKernel4 0 = 0 := by simp [bernoulliKernel4]
  have hK1 : bernoulliKernel4 1 = 0 := by simp [bernoulliKernel4]
  dsimp [em4Antideriv]
  rw [show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, sub_self, hQ0, hQ1, hP0, hP1, hK0, hK1]
  ring

private lemma zetaEMTerm_eq_em4Term_ofReal {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    zetaEMTerm n (r : ℂ) =
      (((1 / (2 * r)) * ((n : ℝ) ^ (-r) - ((n : ℝ) + 1) ^ (-r)) -
          (1 / 12) * ((n : ℝ) ^ (-(r + 1)) - ((n : ℝ) + 1) ^ (-(r + 1))) : ℝ) : ℂ) +
        (((r + 1) * (r + 2) * (r + 3) : ℝ) : ℂ) * zetaEM4Term n (r : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : zetaEMTerm n (r : ℂ) =
      ((∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), (x - (n : ℝ)) * x ^ (-(r + 1)) : ℝ) : ℂ) := by
    rw [zetaEMTerm, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    rw [show -((r : ℂ) + 1) = ((-(r + 1) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hx_pos.le, Complex.ofReal_mul]
  have h2 : zetaEM4Term n (r : ℂ) =
      ((∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ),
        bernoulliKernel4 (x - (n : ℝ)) * x ^ (-(r + 4)) : ℝ) : ℂ) := by
    rw [zetaEM4Term, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    rw [show -((r : ℂ) + 4) = ((-(r + 4) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hx_pos.le, Complex.ofReal_mul]
  rw [h1, h2]
  have hreal := real_zetaEMTerm_eq_em4Term hn hr
  have hreal' :
      (∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), (x - (n : ℝ)) * x ^ (-(r + 1))) =
      ((1 / (2 * r)) * ((n : ℝ) ^ (-r) - ((n : ℝ) + 1) ^ (-r)) -
          (1 / 12) * ((n : ℝ) ^ (-(r + 1)) - ((n : ℝ) + 1) ^ (-(r + 1)))) +
        ((r + 1) * (r + 2) * (r + 3)) *
          (∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), bernoulliKernel4 (x - (n : ℝ)) * x ^ (-(r + 4))) := by
    linarith
  rw [hreal']
  push_cast
  ring

private lemma zetaEMTail_one_eq_em4Tail_ofReal {r : ℝ} (hr : 1 < r) :
    zetaEMTail 1 (r : ℂ) =
      (1 : ℂ) / (2 * (r : ℂ)) - 1 / 12 +
        ((r : ℂ) + 1) * ((r : ℂ) + 2) * ((r : ℂ) + 3) * zetaEM4Tail (r : ℂ) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hr1 : 0 < r + 1 := by linarith
  have hsum_r : HasSum
      (fun k : ℕ => (1 / (2 * r)) * (((1 + k : ℕ) : ℝ) ^ (-r) - (((1 + k : ℕ) : ℝ) + 1) ^ (-r)))
      (1 / (2 * r)) := by
    have h := (hasSum_telescoping_rpow_sub_one hr0).mul_left (1 / 2 : ℝ)
    convert h using 1
    · ext k
      field_simp [hr0.ne']
    · field_simp [hr0.ne']
  have hsum_r1 : HasSum
      (fun k : ℕ => (1 / 12 : ℝ) *
        (((1 + k : ℕ) : ℝ) ^ (-(r + 1)) - (((1 + k : ℕ) : ℝ) + 1) ^ (-(r + 1))))
      (1 / 12 : ℝ) := by
    have h := (hasSum_telescoping_rpow_sub_one hr1).mul_left ((r + 1) / 12)
    convert h using 1
    · ext k
      field_simp [hr1.ne']
    · field_simp [hr1.ne']
  have hsum_tele : HasSum
      (fun k : ℕ => (((1 / (2 * r)) * (((1 + k : ℕ) : ℝ) ^ (-r) - (((1 + k : ℕ) : ℝ) + 1) ^ (-r)) -
        (1 / 12 : ℝ) * (((1 + k : ℕ) : ℝ) ^ (-(r + 1)) -
          (((1 + k : ℕ) : ℝ) + 1) ^ (-(r + 1))) : ℝ) : ℂ))
      ((((1 / (2 * r)) - (1 / 12 : ℝ) : ℝ) : ℂ)) :=
    Complex.hasSum_ofReal.mpr (hsum_r.sub hsum_r1)
  have hsumm4 : Summable (fun k : ℕ => zetaEM4Term (1 + k) (r : ℂ)) := by
    have hτ : 0 < (r : ℂ).re + 3 := by simp; linarith
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_zetaEM4Term_le_of_re_ge (by omega) (by simp; linarith) le_rfl)
      (hasSum_telescoping_rpow_sub_one hτ).summable
  have hsum4 : HasSum
      (fun k : ℕ => (((r + 1) * (r + 2) * (r + 3) : ℝ) : ℂ) * zetaEM4Term (1 + k) (r : ℂ))
      ((((r + 1) * (r + 2) * (r + 3) : ℝ) : ℂ) * zetaEM4Tail (r : ℂ)) :=
    hsumm4.hasSum.mul_left _
  have hcomb := hsum_tele.add hsum4
  have hcongr : (fun k : ℕ => zetaEMTerm (1 + k) (r : ℂ)) =
      fun k : ℕ =>
        (((1 / (2 * r)) * (((1 + k : ℕ) : ℝ) ^ (-r) - (((1 + k : ℕ) : ℝ) + 1) ^ (-r)) -
          (1 / 12 : ℝ) * (((1 + k : ℕ) : ℝ) ^ (-(r + 1)) -
            (((1 + k : ℕ) : ℝ) + 1) ^ (-(r + 1))) : ℝ) : ℂ) +
        (((r + 1) * (r + 2) * (r + 3) : ℝ) : ℂ) * zetaEM4Term (1 + k) (r : ℂ) := by
    ext k
    exact zetaEMTerm_eq_em4Term_ofReal (by omega) hr0
  rw [zetaEMTail, hcongr, hcomb.tsum_eq]
  push_cast
  ring

/-- **Fourth-Order Euler–Maclaurin Continuation of `riemannZeta₁` on `-3 < s.re`:**
For every `s : ℂ` with `-3 < s.re`,
`riemannZeta₁ s = 1 + (s - 1) * (1 / 2 + s / 12 - s * (s + 1) * (s + 2) * (s + 3) * zetaEM4Tail s)`. -/
theorem riemannZeta₁_eulerMaclaurin_order4 {s : ℂ} (hs : -3 < s.re) :
    riemannZeta₁ s =
      1 + (s - 1) * (1 / 2 + s / 12 - s * (s + 1) * (s + 2) * (s + 3) * zetaEM4Tail s) := by
  let U : Set ℂ := {w : ℂ | -3 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt (-3)).isPreconnected
  let G : ℂ → ℂ := fun w =>
    1 + (w - 1) * (1 / 2 + w / 12 - w * (w + 1) * (w + 2) * (w + 3) * zetaEM4Tail w)
  have hG_diff : DifferentiableOn ℂ G U := by
    have hpoly1 : DifferentiableOn ℂ (fun w : ℂ => 1 / 2 + w / 12) U :=
      (differentiableOn_const (1 / 2 : ℂ)).add (differentiableOn_id.div_const 12)
    have hpoly4 : DifferentiableOn ℂ (fun w : ℂ => w * (w + 1) * (w + 2) * (w + 3)) U :=
      (((differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 1))).mul
        (differentiableOn_id.add (differentiableOn_const 2))).mul
        (differentiableOn_id.add (differentiableOn_const 3)))
    exact (differentiableOn_const (1 : ℂ)).add
      ((differentiableOn_id.sub (differentiableOn_const 1)).mul
        (hpoly1.sub (hpoly4.mul differentiableOn_zetaEM4Tail)))
  have hZ1_an : AnalyticOnNhd ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hreal_eq : ∀ r : ℝ, 1 < r → riemannZeta₁ (r : ℂ) = G (r : ℂ) := by
    intro r hr
    have hr_pos : 0 < (r : ℂ).re := by simp; linarith
    have hr_ne1 : (r : ℂ) ≠ 1 := by
      intro h
      have : r = 1 := Complex.ofReal_inj.mp (by simpa using h)
      linarith
    have hr0 : (r : ℂ) ≠ 0 := by
      intro h
      have : r = 0 := Complex.ofReal_inj.mp (by simpa using h)
      linarith
    have hsub_ne : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hr_ne1
    have hZ1 : riemannZeta₁ (r : ℂ) = ((r : ℂ) - 1) * riemannZeta (r : ℂ) := by
      rw [riemannZeta_eq_inv_sub_mul hr_ne1, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul]
    have hEM1 := riemannZeta_eulerMaclaurin (N := 1) le_rfl hr_pos hr_ne1
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow] at hEM1
    rw [hZ1, hEM1, zetaEMTail_one_eq_em4Tail_ofReal hr]
    dsimp [G]
    field_simp [hsub_ne, hr0]
    ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta₁ z = G z := by
    let seq : ℕ → ℂ := fun m => (((2 : ℝ) + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)
    have hseq : Tendsto seq atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun m : ℕ => (2 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 ((2 : ℝ) + 0)) :=
          (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        simpa [seq, Function.comp_def] using (Complex.continuous_ofReal.tendsto (2 : ℝ)).comp h1
      · refine Eventually.of_forall fun m => ?_
        rw [mem_compl_singleton_iff]
        intro h
        have h' : (2 : ℝ) + 1 / ((m : ℝ) + 1) = 2 :=
          Complex.ofReal_inj.mp (by simpa [seq] using h)
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    rw [Filter.Frequently]
    intro hnot
    obtain ⟨m, hm⟩ := (hseq.eventually hnot).exists
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact hm (hreal_eq ((2 : ℝ) + 1 / ((m : ℝ) + 1)) (by linarith))
  have h2_mem : (2 : ℂ) ∈ U := by
    change (-3 : ℝ) < (2 : ℂ).re
    norm_num
  exact hZ1_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_pre h2_mem hfreq hs

/-- **Fourth-Order Euler–Maclaurin Continuation of `riemannZeta` on `-3 < s.re` (`s ≠ 1`):**
For every `s : ℂ` with `-3 < s.re` and `s ≠ 1`,
`riemannZeta s = 1 / 2 + 1 / (s - 1) + s / 12 - s * (s + 1) * (s + 2) * (s + 3) * zetaEM4Tail s`. -/
theorem riemannZeta_eulerMaclaurin_order4 {s : ℂ} (hs : -3 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / 2 + 1 / (s - 1) + s / 12 - s * (s + 1) * (s + 2) * (s + 3) * zetaEM4Tail s := by
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_inv_sub_mul hs1, riemannZeta₁_eulerMaclaurin_order4 hs]
  field_simp [hsub_ne]
  ring

/-- Uniform fifth-degree polynomial upper bound on the entire function `riemannZeta₁` across
`-11 / 4 ≤ w.re ≤ 8` (valid for all `w.im ∈ ℝ`, including `w = 1`). -/
theorem norm_riemannZeta₁_le_poly {w : ℂ} (hlo : -(11 / 4 : ℝ) ≤ w.re) (hhi : w.re ≤ 8) :
    ‖riemannZeta₁ w‖ ≤ 5 * (|w.im| + 12) ^ 5 := by
  have hw3 : -3 < w.re := by linarith
  rw [riemannZeta₁_eulerMaclaurin_order4 hw3]
  set B : ℝ := |w.im| + 12
  have hB12 : (12 : ℝ) ≤ B := by dsimp [B]; linarith [abs_nonneg w.im]
  have hB_pos : 0 < B := by linarith
  have htail : ‖zetaEM4Tail w‖ ≤ 4 := by
    have h1 := norm_zetaEM4Tail_le hw3
    have h2 : 1 / (w.re + 3) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact h1.trans h2
  have hnorm_shift : ∀ c : ℝ, |c| ≤ 3 → ‖w + (c : ℂ)‖ ≤ B := by
    intro c hc
    calc ‖w + (c : ℂ)‖
        ≤ |(w + (c : ℂ)).re| + |(w + (c : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |w.re + c| + |w.im| := by simp
      _ ≤ 12 + |w.im| := by
          have hre_abs : |w.re + c| ≤ 12 := by
            rw [abs_le]
            have hc' := abs_le.mp hc
            constructor <;> linarith
          linarith
      _ = B := by dsimp [B]; ring
  have hw_le : ‖w‖ ≤ B := by simpa using hnorm_shift 0 (by norm_num)
  have hwm1_le : ‖w - 1‖ ≤ B := by
    simpa [sub_eq_add_neg] using hnorm_shift (-1) (by norm_num)
  have hwp1_le : ‖w + 1‖ ≤ B := by simpa using hnorm_shift 1 (by norm_num)
  have hwp2_le : ‖w + 2‖ ≤ B := by simpa using hnorm_shift 2 (by norm_num)
  have hwp3_le : ‖w + 3‖ ≤ B := by simpa using hnorm_shift 3 (by norm_num)
  have hprod4 : ‖w * (w + 1) * (w + 2) * (w + 3) * zetaEM4Tail w‖ ≤ 4 * B ^ 4 := by
    simp only [norm_mul]
    have hp12 : ‖w‖ * ‖w + 1‖ ≤ B * B := mul_le_mul hw_le hwp1_le (norm_nonneg _) hB_pos.le
    have hp123 : ‖w‖ * ‖w + 1‖ * ‖w + 2‖ ≤ B * B * B :=
      mul_le_mul hp12 hwp2_le (norm_nonneg _) (by positivity)
    have hp1234 : ‖w‖ * ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ ≤ B * B * B * B :=
      mul_le_mul hp123 hwp3_le (norm_nonneg _) (by positivity)
    have hp5 : ‖w‖ * ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ * ‖zetaEM4Tail w‖ ≤ (B * B * B * B) * 4 :=
      mul_le_mul hp1234 htail (norm_nonneg _) (by positivity)
    linarith [show (B * B * B * B) * 4 = 4 * B ^ 4 by ring]
  have hinner : ‖(1 / 2 : ℂ) + w / 12 - w * (w + 1) * (w + 2) * (w + 3) * zetaEM4Tail w‖ ≤
      1 / 2 + B / 12 + 4 * B ^ 4 := by
    calc ‖(1 / 2 : ℂ) + w / 12 - w * (w + 1) * (w + 2) * (w + 3) * zetaEM4Tail w‖
        ≤ ‖(1 / 2 : ℂ) + w / 12‖ + ‖w * (w + 1) * (w + 2) * (w + 3) * zetaEM4Tail w‖ :=
          norm_sub_le _ _
      _ ≤ (‖(1 / 2 : ℂ)‖ + ‖w / 12‖) + 4 * B ^ 4 :=
          add_le_add (norm_add_le _ _) hprod4
      _ ≤ (1 / 2 + B / 12) + 4 * B ^ 4 := by
          have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          have hw12 : ‖w / 12‖ ≤ B / 12 := by
            rw [norm_div, show ‖(12 : ℂ)‖ = (12 : ℝ) by norm_num]
            gcongr
          linarith
      _ = 1 / 2 + B / 12 + 4 * B ^ 4 := by ring
  have hmul : ‖w - 1‖ *
      ‖(1 / 2 : ℂ) + w / 12 - w * (w + 1) * (w + 2) * (w + 3) * zetaEM4Tail w‖ ≤
      B * (1 / 2 + B / 12 + 4 * B ^ 4) :=
    mul_le_mul hwm1_le hinner (norm_nonneg _) hB_pos.le
  calc ‖(1 : ℂ) + (w - 1) * (1 / 2 + w / 12 - w * (w + 1) * (w + 2) * (w + 3) * zetaEM4Tail w)‖
      ≤ ‖(1 : ℂ)‖ + ‖(w - 1) * (1 / 2 + w / 12 - w * (w + 1) * (w + 2) * (w + 3) * zetaEM4Tail w)‖ :=
        norm_add_le _ _
    _ = 1 + ‖w - 1‖ *
          ‖(1 / 2 : ℂ) + w / 12 - w * (w + 1) * (w + 2) * (w + 3) * zetaEM4Tail w‖ := by
        rw [norm_one, norm_mul]
    _ ≤ 1 + B * (1 / 2 + B / 12 + 4 * B ^ 4) := by linarith
    _ ≤ 5 * B ^ 5 := by
        have hB2 : 12 ^ 2 ≤ B ^ 2 := by nlinarith
        have hB4 : 12 ^ 4 ≤ B ^ 4 := by nlinarith
        nlinarith

/-- Polynomial growth bound on `riemannZeta` across `-11 / 4 ≤ w.re ≤ 8` for `1 ≤ |w.im|`. -/
theorem norm_riemannZeta_le_poly {w : ℂ} (hlo : -(11 / 4 : ℝ) ≤ w.re) (hhi : w.re ≤ 8)
    (him : 1 ≤ |w.im|) :
    ‖riemannZeta w‖ ≤ 5 * (|w.im| + 12) ^ 5 := by
  have hw_ne1 : w ≠ 1 := by
    intro h
    rw [h, one_im, abs_zero] at him
    linarith
  have hwm1_ge : 1 ≤ ‖w - 1‖ := by
    have h1 : |w.im| = |(w - 1).im| := by simp
    linarith [Complex.abs_im_le_norm (w - 1)]
  rw [riemannZeta_eq_inv_sub_mul hw_ne1, norm_mul, norm_inv]
  have hinv_le : (‖w - 1‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hwm1_ge
  calc (‖w - 1‖)⁻¹ * ‖riemannZeta₁ w‖
      ≤ 1 * (5 * (|w.im| + 12) ^ 5) :=
        mul_le_mul hinv_le (norm_riemannZeta₁_le_poly hlo hhi) (norm_nonneg _) zero_le_one
    _ = 5 * (|w.im| + 12) ^ 5 := one_mul _

/-!
## 2. Local Zero Count & Horizontal/Vertical Zero-Avoiding Contour Bounds
-/

private lemma half_le_log_two_local : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  have hl := Real.log_lt_log (Real.exp_pos 1) he4
  rw [Real.log_exp, h4, Real.log_pow] at hl
  push_cast at hl
  linarith

private lemma riemannZeta₁_eq_zero_iff (s : ℂ) :
    riemannZeta₁ s = 0 ↔ s ∈ riemannZetaZeros := by
  rw [mem_riemannZetaZeros]
  rcases eq_or_ne s 1 with rfl | hs
  · simp [riemannZeta_one_ne_zero]
  · rw [riemannZeta_eq_inv_sub_mul hs, mul_eq_zero, inv_eq_zero, sub_eq_zero]
    simp [hs]

private lemma logDeriv_riemannZeta_eq_sub_add_logDeriv_riemannZeta₁ {s : ℂ}
    (hs1 : s ≠ 1) (hsz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = -(s - 1)⁻¹ + logDeriv riemannZeta₁ s := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hinv : (s - 1)⁻¹ ≠ 0 := inv_ne_zero hsub
  have hz1 : riemannZeta₁ s ≠ 0 := by
    intro h0
    apply hsz
    rw [riemannZeta_eq_inv_sub_mul hs1, h0, mul_zero]
  rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1,
    riemannZeta_eq_inv_sub_mul hs1]
  field_simp [hinv, hz1]

private lemma norm_riemannZeta₁_five_quarters_ge (t : ℝ) :
    (1 / 48 : ℝ) ≤ ‖riemannZeta₁ (((5 / 4 : ℝ) : ℂ) + I * (t : ℂ))‖ := by
  let s₀ : ℂ := ((5 / 4 : ℝ) : ℂ) + I * (t : ℂ)
  have hs₀_re : s₀.re = 5 / 4 := by simp [s₀]
  have hs₀_ne1 : s₀ ≠ 1 := by
    intro h
    have : s₀.re = (1 : ℂ).re := congrArg Complex.re h
    rw [hs₀_re, one_re] at this
    norm_num at this
  have hsub_ge : (1 / 4 : ℝ) ≤ ‖s₀ - 1‖ := by
    have hre : |(s₀ - 1).re| = 1 / 4 := by
      rw [sub_re, hs₀_re, one_re]
      norm_num
    rw [← hre]
    exact Complex.abs_re_le_norm (s₀ - 1)
  have hzeta_ge : (1 / 12 : ℝ) ≤ ‖riemannZeta s₀‖ := by
    have h := norm_riemannZeta_ge_third_sub_one (s := s₀)
      (by rw [hs₀_re]; norm_num) (by rw [hs₀_re]; norm_num)
    rw [hs₀_re] at h
    linarith
  have hsub_ne : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs₀_ne1
  have hZ1 : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by
    rw [riemannZeta_eq_inv_sub_mul hs₀_ne1, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul]
  rw [hZ1, norm_mul]
  calc (1 / 48 : ℝ) = (1 / 4 : ℝ) * (1 / 12 : ℝ) := by norm_num
    _ ≤ ‖s₀ - 1‖ * ‖riemannZeta s₀‖ :=
        mul_le_mul hsub_ge hzeta_ge (by positivity) (norm_nonneg _)

/-- Finiteness and explicit `O(log (|t| + 20))` bound on the number of zeros of `riemannZeta` in
the strip box `[-1 / 4, 11 / 4] × [t - 1, t + 1]`, valid uniformly for all `t : ℝ`. -/
theorem unit_box_riemannZetaZeros_ncard_le (t : ℝ) :
    (riemannZetaZeros ∩ {ρ : ℂ | -(1 / 4 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 11 / 4 ∧ |ρ.im - t| ≤ 1}).Finite ∧
    (((riemannZetaZeros ∩
      {ρ : ℂ | -(1 / 4 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 11 / 4 ∧ |ρ.im - t| ≤ 1}).ncard : ℕ) : ℝ) ≤
      16 * Real.log (|t| + 20) := by
  let s₀ : ℂ := ((5 / 4 : ℝ) : ℂ) + I * (t : ℂ)
  have hs₀_re : s₀.re = 5 / 4 := by simp [s₀]
  have hs₀_im : s₀.im = t := by simp [s₀]
  have hR_pos : (0 : ℝ) < 4 := by norm_num
  have hRR' : (4 : ℝ) < 5 := by norm_num
  have hs₀_ge : (1 / 48 : ℝ) ≤ ‖riemannZeta₁ s₀‖ := norm_riemannZeta₁_five_quarters_ge t
  have hs₀_ne0 : riemannZeta₁ s₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  let M : ℝ := 5 * (|t| + 16) ^ 5
  have hM_sphere : ∀ z ∈ sphere s₀ 4, ‖riemannZeta₁ z‖ ≤ M := by
    intro z hz
    have hzn : ‖z - s₀‖ = 4 := mem_sphere_iff_norm.mp hz
    have hz_re : |z.re - 5 / 4| ≤ 4 := by
      calc |z.re - 5 / 4| = |(z - s₀).re| := by simp [hs₀_re]
        _ ≤ ‖z - s₀‖ := Complex.abs_re_le_norm _
        _ = 4 := hzn
    have hz_im : |z.im - t| ≤ 4 := by
      calc |z.im - t| = |(z - s₀).im| := by simp [hs₀_im]
        _ ≤ ‖z - s₀‖ := Complex.abs_im_le_norm _
        _ = 4 := hzn
    rw [abs_le] at hz_re
    have hzim_le : |z.im| + 12 ≤ |t| + 16 := by
      have h1 : |z.im| - |t| ≤ |z.im - t| := abs_sub_abs_le_abs_sub z.im t
      linarith
    calc ‖riemannZeta₁ z‖
        ≤ 5 * (|z.im| + 12) ^ 5 := norm_riemannZeta₁_le_poly (by linarith) (by linarith)
      _ ≤ 5 * (|t| + 16) ^ 5 := by gcongr
  obtain ⟨zeros, _, hzero_iff, _, hlen_le, _⟩ :=
    landau_logDeriv_decomposition hR_pos hRR' differentiable_riemannZeta₁.differentiableOn
      hs₀_ne0 hM_sphere
  let S : Set ℂ := riemannZetaZeros ∩
    {ρ : ℂ | -(1 / 4 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 11 / 4 ∧ |ρ.im - t| ≤ 1}
  have hsub : S ⊆ (zeros.toFinset : Set ℂ) := by
    intro ρ ⟨hρ_zero, hρ_lo, hρ_hi, hρ_im⟩
    rw [Finset.mem_coe, List.mem_toFinset]
    have hρ_cb : ρ ∈ closedBall s₀ (4 / 2) := by
      rw [mem_closedBall_iff_norm]
      have hsq : ‖ρ - s₀‖ ^ 2 ≤ (4 / 2 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : (ρ - s₀).re = ρ.re - 5 / 4 := by simp [hs₀_re]
        have h2 : (ρ - s₀).im = ρ.im - t := by simp [hs₀_im]
        rw [h1, h2]
        have hre2 : (ρ.re - 5 / 4) * (ρ.re - 5 / 4) ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith
        have him2 : (ρ.im - t) * (ρ.im - t) ≤ 1 ^ 2 := by nlinarith [abs_le.mp hρ_im]
        linarith
      nlinarith [norm_nonneg (ρ - s₀)]
    exact (hzero_iff ρ hρ_cb).mp ((riemannZeta₁_eq_zero_iff ρ).mpr hρ_zero)
  have hS_fin : S.Finite := zeros.toFinset.finite_toSet.subset hsub
  refine ⟨hS_fin, ?_⟩
  have hncard_le : S.ncard ≤ zeros.length := by
    calc S.ncard ≤ (zeros.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub
      _ = zeros.toFinset.card := Set.ncard_coe_finset _
      _ ≤ zeros.length := List.toFinset_card_le zeros
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hdiv_pos : 0 < M / ‖riemannZeta₁ s₀‖ := div_pos hM_pos (norm_pos_iff.mpr hs₀_ne0)
  have hdiv_le : M / ‖riemannZeta₁ s₀‖ ≤ (|t| + 20) ^ 8 := by
    have h20 : (20 : ℝ) ≤ |t| + 20 := by linarith [abs_nonneg t]
    have h240 : (240 : ℝ) ≤ (|t| + 20) ^ 3 := by
      calc (240 : ℝ) ≤ 20 ^ 3 := by norm_num
        _ ≤ (|t| + 20) ^ 3 := pow_le_pow_left₀ (by norm_num) h20 3
    have h16_le : (|t| + 16) ^ 5 ≤ (|t| + 20) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    calc M / ‖riemannZeta₁ s₀‖ ≤ M / (1 / 48 : ℝ) :=
          div_le_div_of_nonneg_left hM_pos.le (by norm_num) hs₀_ge
      _ = 240 * (|t| + 16) ^ 5 := by dsimp [M]; ring
      _ ≤ (|t| + 20) ^ 3 * (|t| + 20) ^ 5 :=
          mul_le_mul h240 h16_le (by positivity) (by positivity)
      _ = (|t| + 20) ^ 8 := by ring
  have hlog_le : Real.log (M / ‖riemannZeta₁ s₀‖) ≤ 8 * Real.log (|t| + 20) := by
    have hl := Real.log_le_log hdiv_pos hdiv_le
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  calc ((S.ncard : ℕ) : ℝ) ≤ (zeros.length : ℝ) := by exact_mod_cast hncard_le
    _ ≤ 2 * Real.log (M / ‖riemannZeta₁ s₀‖) := hlen_le
    _ ≤ 16 * Real.log (|t| + 20) := by linarith

/-- Universal zero-distance bound on `‖logDeriv riemannZeta z‖` across `1 / 2 ≤ z.re ≤ 2` (`z ≠ 1`),
valid at all heights `z.im ∈ ℝ` (including `z.im = 0`). -/
theorem norm_logDeriv_riemannZeta_le_of_dist_zeros_half {z : ℂ} {d : ℝ}
    (hlo : 1 / 2 ≤ z.re) (hhi : z.re ≤ 2) (hz1 : z ≠ 1) (hd : 0 < d)
    (hdist : ∀ ρ ∈ riemannZetaZeros,
      -(1 / 4 : ℝ) ≤ ρ.re → ρ.re ≤ 11 / 4 → |ρ.im - z.im| ≤ 3 / 2 → d ≤ ‖z - ρ‖) :
    ‖logDeriv riemannZeta z‖ ≤
      1 / ‖z - 1‖ + (2 / d + 20) * (9 * Real.log (|z.im| + 20)) := by
  let s₀ : ℂ := ((5 / 4 : ℝ) : ℂ) + I * (z.im : ℂ)
  have hs₀_re : s₀.re = 5 / 4 := by simp [s₀]
  have hs₀_im : s₀.im = z.im := by simp [s₀]
  have hR_pos : (0 : ℝ) < 3 := by norm_num
  have hRR' : (3 : ℝ) < 4 := by norm_num
  have hs₀_ge : (1 / 48 : ℝ) ≤ ‖riemannZeta₁ s₀‖ := norm_riemannZeta₁_five_quarters_ge z.im
  have hs₀_ne0 : riemannZeta₁ s₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hz_mem_q : z ∈ closedBall s₀ ((3 : ℝ) / 4) := by
    rw [mem_closedBall_iff_norm]
    have hsub : z - s₀ = ((z.re - 5 / 4 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hs₀_re]
      · simp [hs₀_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  let M : ℝ := 5 * (|z.im| + 16) ^ 5
  have hM_sphere : ∀ w ∈ sphere s₀ 3, ‖riemannZeta₁ w‖ ≤ M := by
    intro w hw
    have hwn : ‖w - s₀‖ = 3 := mem_sphere_iff_norm.mp hw
    have hw_re : |w.re - 5 / 4| ≤ 3 := by
      calc |w.re - 5 / 4| = |(w - s₀).re| := by simp [hs₀_re]
        _ ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
        _ = 3 := hwn
    have hw_im : |w.im - z.im| ≤ 3 := by
      calc |w.im - z.im| = |(w - s₀).im| := by simp [hs₀_im]
        _ ≤ ‖w - s₀‖ := Complex.abs_im_le_norm _
        _ = 3 := hwn
    rw [abs_le] at hw_re
    have hwim_le : |w.im| + 12 ≤ |z.im| + 16 := by
      have h1 : |w.im| - |z.im| ≤ |w.im - z.im| := abs_sub_abs_le_abs_sub w.im z.im
      linarith
    calc ‖riemannZeta₁ w‖
        ≤ 5 * (|w.im| + 12) ^ 5 := norm_riemannZeta₁_le_poly (by linarith) (by linarith)
      _ ≤ 5 * (|z.im| + 16) ^ 5 := by gcongr
  have hzeros_cb : ∀ ρ ∈ closedBall s₀ ((3 : ℝ) / 2), riemannZeta₁ ρ = 0 → d ≤ ‖z - ρ‖ := by
    intro ρ hρ hρ1
    have hρn : ‖ρ - s₀‖ ≤ 3 / 2 := mem_closedBall_iff_norm.mp hρ
    have hρ_re : |ρ.re - 5 / 4| ≤ 3 / 2 := by
      calc |ρ.re - 5 / 4| = |(ρ - s₀).re| := by simp [hs₀_re]
        _ ≤ ‖ρ - s₀‖ := Complex.abs_re_le_norm _
        _ ≤ 3 / 2 := hρn
    have hρ_im : |ρ.im - z.im| ≤ 3 / 2 := by
      calc |ρ.im - z.im| = |(ρ - s₀).im| := by simp [hs₀_im]
        _ ≤ ‖ρ - s₀‖ := Complex.abs_im_le_norm _
        _ ≤ 3 / 2 := hρn
    rw [abs_le] at hρ_re
    exact hdist ρ ((riemannZeta₁_eq_zero_iff ρ).mp hρ1) (by linarith) (by linarith) hρ_im
  have hzz : riemannZeta z ≠ 0 := by
    intro hz0
    have h0 := hdist z hz0 (by linarith) (by linarith) (by simp; norm_num)
    rw [sub_self, norm_zero] at h0
    linarith
  have hlandau := landau_norm_logDeriv_le_of_dist_zeros hR_pos hRR'
    differentiable_riemannZeta₁.differentiableOn hs₀_ne0 hM_sphere hz_mem_q hd hzeros_cb
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hdiv_pos : 0 < M / ‖riemannZeta₁ s₀‖ := div_pos hM_pos (norm_pos_iff.mpr hs₀_ne0)
  have hdiv_le : M / ‖riemannZeta₁ s₀‖ ≤ (|z.im| + 20) ^ 8 := by
    have h20 : (20 : ℝ) ≤ |z.im| + 20 := by linarith [abs_nonneg z.im]
    have h240 : (240 : ℝ) ≤ (|z.im| + 20) ^ 3 := by
      calc (240 : ℝ) ≤ 20 ^ 3 := by norm_num
        _ ≤ (|z.im| + 20) ^ 3 := pow_le_pow_left₀ (by norm_num) h20 3
    have h16_le : (|z.im| + 16) ^ 5 ≤ (|z.im| + 20) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    calc M / ‖riemannZeta₁ s₀‖ ≤ M / (1 / 48 : ℝ) :=
          div_le_div_of_nonneg_left hM_pos.le (by norm_num) hs₀_ge
      _ = 240 * (|z.im| + 16) ^ 5 := by dsimp [M]; ring
      _ ≤ (|z.im| + 20) ^ 3 * (|z.im| + 20) ^ 5 :=
          mul_le_mul h240 h16_le (by positivity) (by positivity)
      _ = (|z.im| + 20) ^ 8 := by ring
  have hlog20_ge1 : (1 : ℝ) ≤ Real.log (|z.im| + 20) := by
    have he_le : Real.exp 1 ≤ |z.im| + 20 := by
      have he3 : Real.exp 1 ≤ 3 := by
        have h := Real.exp_one_lt_d9
        linarith
      linarith [abs_nonneg z.im]
    have hl := Real.log_le_log (Real.exp_pos 1) he_le
    rwa [Real.log_exp] at hl
  have hlog_ratio : Real.log (M / ‖riemannZeta₁ s₀‖) + 1 ≤ 9 * Real.log (|z.im| + 20) := by
    have hl := Real.log_le_log hdiv_pos hdiv_le
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  have hlog_nn : 0 ≤ Real.log (M / ‖riemannZeta₁ s₀‖) + 1 := by
    have hs₀_le_M : ‖riemannZeta₁ s₀‖ ≤ M := by
      calc ‖riemannZeta₁ s₀‖
          ≤ 5 * (|s₀.im| + 12) ^ 5 :=
            norm_riemannZeta₁_le_poly (by rw [hs₀_re]; norm_num) (by rw [hs₀_re]; norm_num)
        _ ≤ 5 * (|z.im| + 16) ^ 5 := by rw [hs₀_im]; gcongr; norm_num
    have : 0 ≤ Real.log (M / ‖riemannZeta₁ s₀‖) :=
      Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hs₀_ne0)).mpr hs₀_le_M)
    linarith
  have hcoeff : 2 / d + 50 / (3 : ℝ) ≤ 2 / d + 20 := by norm_num
  have hmul : (2 / d + 50 / (3 : ℝ)) * (Real.log (M / ‖riemannZeta₁ s₀‖) + 1) ≤
      (2 / d + 20) * (9 * Real.log (|z.im| + 20)) :=
    mul_le_mul hcoeff hlog_ratio hlog_nn (by positivity)
  rw [logDeriv_riemannZeta_eq_sub_add_logDeriv_riemannZeta₁ hz1 hzz]
  calc ‖-(z - 1)⁻¹ + logDeriv riemannZeta₁ z‖
      ≤ ‖-(z - 1)⁻¹‖ + ‖logDeriv riemannZeta₁ z‖ := norm_add_le _ _
    _ = 1 / ‖z - 1‖ + ‖logDeriv riemannZeta₁ z‖ := by rw [norm_neg, norm_inv, one_div]
    _ ≤ 1 / ‖z - 1‖ + (2 / d + 50 / (3 : ℝ)) * (Real.log (M / ‖riemannZeta₁ s₀‖) + 1) := by
        linarith
    _ ≤ 1 / ‖z - 1‖ + (2 / d + 20) * (9 * Real.log (|z.im| + 20)) := by linarith

/-- Elementary midpoint pigeonhole lemma: in any interval `[a, a + W]` (`0 < W`), among the
`B.card + 1` equally spaced midpoints there is one at distance at least `W / (2 * (B.card + 1))`
from every point of `B : Finset ℝ`. -/
theorem exists_midpoint_avoiding_finset {a W : ℝ} (hW : 0 < W) (B : Finset ℝ) :
    ∃ x ∈ Set.Icc a (a + W), ∀ b ∈ B, W / (2 * ((B.card : ℝ) + 1)) ≤ |x - b| := by
  let N : ℕ := B.card + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  let mid : ℕ → ℝ := fun k => a + W * (2 * (k : ℝ) + 1) / (2 * (N : ℝ))
  let eps : ℝ := W / (2 * (N : ℝ))
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  let bad : ℝ → Finset ℕ := fun b => (Finset.range N).filter (fun k => |mid k - b| < eps)
  have hbad_card : ∀ b : ℝ, (bad b).card ≤ 1 := by
    intro b
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    have hk₁' : |mid k₁ - b| < eps := (Finset.mem_filter.mp hk₁).2
    have hk₂' : |mid k₂ - b| < eps := (Finset.mem_filter.mp hk₂).2
    have hdiff : |mid k₁ - mid k₂| < 2 * eps := by
      calc |mid k₁ - mid k₂| = |(mid k₁ - b) - (mid k₂ - b)| := by ring_nf
        _ ≤ |mid k₁ - b| + |mid k₂ - b| := abs_sub _ _
        _ < eps + eps := add_lt_add hk₁' hk₂'
        _ = 2 * eps := by ring
    have hmid_diff : mid k₁ - mid k₂ = (W / (N : ℝ)) * ((k₁ : ℝ) - (k₂ : ℝ)) := by
      dsimp [mid]
      field_simp [hN_pos.ne']
      ring
    have h2eps : 2 * eps = (W / (N : ℝ)) * 1 := by
      dsimp [eps]
      field_simp [hN_pos.ne']
    rw [hmid_diff, abs_mul, abs_of_pos (div_pos hW hN_pos), h2eps] at hdiff
    have hlt1 : |(k₁ : ℝ) - (k₂ : ℝ)| < 1 :=
      lt_of_mul_lt_mul_left hdiff (div_pos hW hN_pos).le
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge1 : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
        have : k₁ + 1 ≤ k₂ := hlt
        have hc : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hlt1
      linarith
    · have hge1 : (1 : ℝ) ≤ (k₁ : ℝ) - (k₂ : ℝ) := by
        have : k₂ + 1 ≤ k₁ := hgt
        have hc : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_of_nonneg (by linarith)] at hlt1
      linarith
  have hunion_lt : (B.biUnion bad).card < (Finset.range N).card := by
    calc (B.biUnion bad).card
        ≤ ∑ b ∈ B, (bad b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B, 1 := Finset.sum_le_sum fun b _ => hbad_card b
      _ = B.card := by simp
      _ < N := by dsimp [N]; omega
      _ = (Finset.range N).card := (Finset.card_range N).symm
  have hex : ∃ k ∈ Finset.range N, k ∉ B.biUnion bad := by
    by_contra hall
    push Not at hall
    exact (not_le_of_gt hunion_lt) (Finset.card_le_card hall)
  obtain ⟨k, hk_range, hk_not⟩ := hex
  have hk_lt : k < N := Finset.mem_range.mp hk_range
  refine ⟨mid k, ?_, ?_⟩
  · constructor
    · dsimp [mid]
      have : 0 ≤ W * (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) := by positivity
      linarith
    · dsimp [mid]
      have hk_le : 2 * (k : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        have : k + 1 ≤ N := hk_lt
        have hc : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hdiv_le : W * (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) ≤ W := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  · intro b hb
    have hk_nb : k ∉ bad b := fun h => hk_not (Finset.mem_biUnion.mpr ⟨b, hb, h⟩)
    have hnlt : ¬ |mid k - b| < eps := fun hlt =>
      hk_nb (Finset.mem_filter.mpr ⟨hk_range, hlt⟩)
    have hge : eps ≤ |mid k - b| := not_lt.mp hnlt
    simpa [eps, N] using hge

/-- **Horizontal Zero-Avoiding Cut Theorem (`exists_horizontal_cut_logDeriv_bound`):**
There exists a universal constant `C_cut > 0` such that for every `T ≥ 20`, there exists
`T₁ ∈ [T, T + 1]` avoiding all zeros of `riemannZeta` in `[1 / 2, 2]` at ordinates `±T₁`, with
`‖logDeriv riemannZeta (σ ± I * T₁)‖ ≤ C_cut * (log T) ^ 2` uniformly for all `σ ∈ [1 / 2, 2]`. -/
theorem exists_horizontal_cut_logDeriv_bound :
    ∃ C_cut : ℝ, 0 < C_cut ∧
      ∀ T : ℝ, 20 ≤ T →
        ∃ T₁ ∈ Set.Icc T (T + 1),
          (∀ ρ ∈ riemannZetaZeros, ρ.re ∈ Set.Icc (1 / 2 : ℝ) 2 → ρ.im ≠ T₁ ∧ ρ.im ≠ -T₁) ∧
          ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
            ‖logDeriv riemannZeta ((σ : ℂ) + Complex.I * (T₁ : ℂ))‖ ≤
              C_cut * (Real.log T) ^ 2 ∧
            ‖logDeriv riemannZeta ((σ : ℂ) - Complex.I * (T₁ : ℂ))‖ ≤
              C_cut * (Real.log T) ^ 2 := by
  refine ⟨30000, by norm_num, fun T hT => ?_⟩
  have hlogT_ge2 : (2 : ℝ) ≤ Real.log T := by
    have h16 : (2 : ℝ) ^ 4 ≤ T := by norm_num; linarith
    have hl := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith [half_le_log_two_local]
  have hlog_shift : ∀ u : ℝ, |u| ≤ T + 2 → Real.log (|u| + 20) ≤ 2 * Real.log T := by
    intro u hu
    have hle : |u| + 20 ≤ T ^ 2 := by nlinarith [abs_nonneg u]
    have hl := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  have hbox0 := unit_box_riemannZetaZeros_ncard_le (T - 1 / 2)
  have hbox1 := unit_box_riemannZetaZeros_ncard_le (T + 3 / 2)
  have hbox2 := unit_box_riemannZetaZeros_ncard_le (-(T - 1 / 2))
  have hbox3 := unit_box_riemannZetaZeros_ncard_le (-(T + 3 / 2))
  let F : Finset ℂ :=
    hbox0.1.toFinset ∪ hbox1.1.toFinset ∪ hbox2.1.toFinset ∪ hbox3.1.toFinset
  have hF_card : (F.card : ℝ) ≤ 128 * Real.log T := by
    have hc : F.card ≤ hbox0.1.toFinset.card + hbox1.1.toFinset.card +
        hbox2.1.toFinset.card + hbox3.1.toFinset.card := by
      dsimp [F]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    have hc_real : (F.card : ℝ) ≤
        (hbox0.1.toFinset.card : ℝ) + (hbox1.1.toFinset.card : ℝ) +
          (hbox2.1.toFinset.card : ℝ) + (hbox3.1.toFinset.card : ℝ) := by
      exact_mod_cast hc
    have heq0 : (hbox0.1.toFinset.card : ℝ) ≤ 32 * Real.log T := by
      have hc0 : hbox0.1.toFinset.card = _ := (Set.ncard_eq_toFinset_card _ hbox0.1).symm
      have hcr0 : (hbox0.1.toFinset.card : ℝ) ≤ 16 * Real.log (|T - 1 / 2| + 20) := by
        rw [hc0]; exact hbox0.2
      have hl0 := hlog_shift (T - 1 / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
      linarith
    have heq1 : (hbox1.1.toFinset.card : ℝ) ≤ 32 * Real.log T := by
      have hc1 : hbox1.1.toFinset.card = _ := (Set.ncard_eq_toFinset_card _ hbox1.1).symm
      have hcr1 : (hbox1.1.toFinset.card : ℝ) ≤ 16 * Real.log (|T + 3 / 2| + 20) := by
        rw [hc1]; exact hbox1.2
      have hl1 := hlog_shift (T + 3 / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
      linarith
    have heq2 : (hbox2.1.toFinset.card : ℝ) ≤ 32 * Real.log T := by
      have hc2 : hbox2.1.toFinset.card = _ := (Set.ncard_eq_toFinset_card _ hbox2.1).symm
      have hcr2 : (hbox2.1.toFinset.card : ℝ) ≤ 16 * Real.log (|(-(T - 1 / 2))| + 20) := by
        rw [hc2]; exact hbox2.2
      have hl2 := hlog_shift (-(T - 1 / 2))
        (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
      linarith
    have heq3 : (hbox3.1.toFinset.card : ℝ) ≤ 32 * Real.log T := by
      have hc3 : hbox3.1.toFinset.card = _ := (Set.ncard_eq_toFinset_card _ hbox3.1).symm
      have hcr3 : (hbox3.1.toFinset.card : ℝ) ≤ 16 * Real.log (|(-(T + 3 / 2))| + 20) := by
        rw [hc3]; exact hbox3.2
      have hl3 := hlog_shift (-(T + 3 / 2))
        (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
      linarith
    linarith
  let B : Finset ℝ := F.image (fun ρ => |ρ.im|)
  have hB_card : (B.card : ℝ) ≤ 128 * Real.log T := by
    calc (B.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ 128 * Real.log T := hF_card
  obtain ⟨T₁, hT₁_mem, hT₁_avoid⟩ := exists_midpoint_avoiding_finset (a := T) (W := 1) zero_lt_one B
  have hT₁_ge : 20 ≤ T₁ := le_trans hT hT₁_mem.1
  have hT₁_le : T₁ ≤ T + 1 := hT₁_mem.2
  let d : ℝ := 1 / (2 * ((B.card : ℝ) + 1))
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have h1d_le : 1 / d ≤ 258 * Real.log T := by
    dsimp [d]
    rw [one_div_one_div]
    linarith
  have hmem_F_pos : ∀ ρ ∈ riemannZetaZeros,
      -(1 / 4 : ℝ) ≤ ρ.re → ρ.re ≤ 11 / 4 → |ρ.im - T₁| ≤ 3 / 2 → ρ ∈ F := by
    intro ρ hρ hlo hhi him
    have him' := abs_le.mp him
    by_cases hsplit : ρ.im ≤ T + 1 / 2
    · have h0 : ρ ∈ hbox0.1.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨hρ, hlo, hhi, abs_le.mpr ⟨by linarith [hT₁_mem.1], by linarith⟩⟩
      dsimp [F]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h0))
    · have h1 : ρ ∈ hbox1.1.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨hρ, hlo, hhi, abs_le.mpr ⟨by linarith, by linarith [hT₁_mem.2]⟩⟩
      dsimp [F]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
  have hmem_F_neg : ∀ ρ ∈ riemannZetaZeros,
      -(1 / 4 : ℝ) ≤ ρ.re → ρ.re ≤ 11 / 4 → |ρ.im - (-T₁)| ≤ 3 / 2 → ρ ∈ F := by
    intro ρ hρ hlo hhi him
    have him' := abs_le.mp him
    by_cases hsplit : -(T + 1 / 2) ≤ ρ.im
    · have h2 : ρ ∈ hbox2.1.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨hρ, hlo, hhi, abs_le.mpr ⟨by linarith, by linarith [hT₁_mem.1]⟩⟩
      dsimp [F]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
    · have h3 : ρ ∈ hbox3.1.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨hρ, hlo, hhi, abs_le.mpr ⟨by linarith [hT₁_mem.2], by linarith⟩⟩
      dsimp [F]
      exact Finset.mem_union_right _ h3
  have hT₁_nonneg : 0 ≤ T₁ := by linarith
  refine ⟨T₁, hT₁_mem, ?_, ?_⟩
  · intro ρ hρ hρ_re
    constructor
    · intro heq
      have hmem : ρ ∈ F := hmem_F_pos ρ hρ (by linarith [hρ_re.1]) (by linarith [hρ_re.2])
        (by rw [heq, sub_self, abs_zero]; norm_num)
      have hb : |ρ.im| ∈ B := Finset.mem_image_of_mem _ hmem
      have hd_le := hT₁_avoid |ρ.im| hb
      rw [heq, abs_of_nonneg hT₁_nonneg, sub_self, abs_zero] at hd_le
      linarith
    · intro heq
      have hmem : ρ ∈ F := hmem_F_neg ρ hρ (by linarith [hρ_re.1]) (by linarith [hρ_re.2])
        (by rw [heq, sub_self, abs_zero]; norm_num)
      have hb : |ρ.im| ∈ B := Finset.mem_image_of_mem _ hmem
      have hd_le := hT₁_avoid |ρ.im| hb
      rw [heq, abs_neg, abs_of_nonneg hT₁_nonneg, sub_self, abs_zero] at hd_le
      linarith
  · intro σ hσ
    let z_pos : ℂ := (σ : ℂ) + I * (T₁ : ℂ)
    let z_neg : ℂ := (σ : ℂ) - I * (T₁ : ℂ)
    have hz_pos_re : z_pos.re = σ := by simp [z_pos]
    have hz_pos_im : z_pos.im = T₁ := by simp [z_pos]
    have hz_neg_re : z_neg.re = σ := by simp [z_neg]
    have hz_neg_im : z_neg.im = -T₁ := by simp [z_neg]
    have hz_pos_ne1 : z_pos ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      rw [hz_pos_im, one_im] at this
      linarith
    have hz_neg_ne1 : z_neg ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      rw [hz_neg_im, one_im] at this
      linarith
    have hlog_T₁ : Real.log (|T₁| + 20) ≤ 2 * Real.log T :=
      hlog_shift T₁ (by rw [abs_of_nonneg hT₁_nonneg]; linarith)
    have hbound_common :
        1 / (20 : ℝ) + (2 / d + 20) * (9 * (2 * Real.log T)) ≤ 30000 * (Real.log T) ^ 2 := by
      have h2d : 2 / d ≤ 516 * Real.log T := by
        have hrew : 2 / d = 2 * (1 / d) := by ring
        linarith only [hrew, h1d_le]
      nlinarith only [h2d, hlogT_ge2]
    constructor
    · have h1 : ‖logDeriv riemannZeta z_pos‖ ≤
          1 / ‖z_pos - 1‖ + (2 / d + 20) * (9 * Real.log (|z_pos.im| + 20)) := by
        refine norm_logDeriv_riemannZeta_le_of_dist_zeros_half
          (by rw [hz_pos_re]; exact hσ.1) (by rw [hz_pos_re]; exact hσ.2) hz_pos_ne1 hd_pos ?_
        intro ρ hρ hlo hhi him
        rw [hz_pos_im] at him
        have hF := hmem_F_pos ρ hρ hlo hhi him
        have hb : |ρ.im| ∈ B := Finset.mem_image_of_mem _ hF
        calc d ≤ |T₁ - (|ρ.im|)| := hT₁_avoid (|ρ.im|) hb
          _ = |(|T₁|) - (|ρ.im|)| := by rw [abs_of_nonneg hT₁_nonneg]
          _ ≤ |T₁ - ρ.im| := abs_abs_sub_abs_le_abs_sub T₁ ρ.im
          _ = |(z_pos - ρ).im| := by simp [hz_pos_im]
          _ ≤ ‖z_pos - ρ‖ := Complex.abs_im_le_norm _
      have hpole : 1 / ‖z_pos - 1‖ ≤ 1 / 20 := by
        have him_ge : (20 : ℝ) ≤ ‖z_pos - 1‖ := by
          calc (20 : ℝ) ≤ |T₁| := by rw [abs_of_nonneg hT₁_nonneg]; exact hT₁_ge
            _ = |(z_pos - 1).im| := by simp [hz_pos_im]
            _ ≤ ‖z_pos - 1‖ := Complex.abs_im_le_norm _
        exact one_div_le_one_div_of_le (by norm_num) him_ge
      have h2d20_nn : 0 ≤ 2 / d + 20 :=
        add_nonneg (div_nonneg zero_le_two hd_pos.le) (by norm_num)
      rw [hz_pos_im] at h1
      calc ‖logDeriv riemannZeta z_pos‖
          ≤ 1 / ‖z_pos - 1‖ + (2 / d + 20) * (9 * Real.log (|T₁| + 20)) := h1
        _ ≤ 1 / 20 + (2 / d + 20) * (9 * (2 * Real.log T)) :=
            add_le_add hpole (mul_le_mul_of_nonneg_left (by linarith only [hlog_T₁]) h2d20_nn)
        _ ≤ 30000 * (Real.log T) ^ 2 := hbound_common
    · have h1 : ‖logDeriv riemannZeta z_neg‖ ≤
          1 / ‖z_neg - 1‖ + (2 / d + 20) * (9 * Real.log (|z_neg.im| + 20)) := by
        refine norm_logDeriv_riemannZeta_le_of_dist_zeros_half
          (by rw [hz_neg_re]; exact hσ.1) (by rw [hz_neg_re]; exact hσ.2) hz_neg_ne1 hd_pos ?_
        intro ρ hρ hlo hhi him
        rw [hz_neg_im] at him
        have hF := hmem_F_neg ρ hρ hlo hhi him
        have hb : |ρ.im| ∈ B := Finset.mem_image_of_mem _ hF
        calc d ≤ |T₁ - (|ρ.im|)| := hT₁_avoid (|ρ.im|) hb
          _ = |(|(-T₁)|) - (|ρ.im|)| := by rw [abs_neg, abs_of_nonneg hT₁_nonneg]
          _ ≤ |-T₁ - ρ.im| := abs_abs_sub_abs_le_abs_sub (-T₁) ρ.im
          _ = |(z_neg - ρ).im| := by simp [hz_neg_im]
          _ ≤ ‖z_neg - ρ‖ := Complex.abs_im_le_norm _
      have hpole : 1 / ‖z_neg - 1‖ ≤ 1 / 20 := by
        have him_ge : (20 : ℝ) ≤ ‖z_neg - 1‖ := by
          calc (20 : ℝ) ≤ |-T₁| := by rw [abs_neg, abs_of_nonneg hT₁_nonneg]; exact hT₁_ge
            _ = |(z_neg - 1).im| := by simp [hz_neg_im]
            _ ≤ ‖z_neg - 1‖ := Complex.abs_im_le_norm _
        exact one_div_le_one_div_of_le (by norm_num) him_ge
      have h2d20_nn : 0 ≤ 2 / d + 20 :=
        add_nonneg (div_nonneg zero_le_two hd_pos.le) (by norm_num)
      rw [hz_neg_im, abs_neg] at h1
      calc ‖logDeriv riemannZeta z_neg‖
          ≤ 1 / ‖z_neg - 1‖ + (2 / d + 20) * (9 * Real.log (|T₁| + 20)) := h1
        _ ≤ 1 / 20 + (2 / d + 20) * (9 * (2 * Real.log T)) :=
            add_le_add hpole (mul_le_mul_of_nonneg_left (by linarith only [hlog_T₁]) h2d20_nn)
        _ ≤ 30000 * (Real.log T) ^ 2 := hbound_common

/-- **Vertical Nudged Half-Line `ζ' / ζ` Bound (`exists_vertical_half_line_logDeriv_bound`):**
There exists a universal constant `C_vert > 0` such that for every `T ≥ 20`, there exists a
zero-avoiding vertical abscissa `σ_half ∈ [1 / 2, 1 / 2 + 1 / log T]` satisfying
`(∀ ρ ∈ riemannZetaZeros, |ρ.im| ≤ T + 1 → ρ.re ≠ σ_half)` and
`‖logDeriv riemannZeta (σ_half + I * t)‖ ≤ C_vert * T * (log T) ^ 3` for all
`t ∈ [-(T + 1), T + 1]` (hence in particular for all `t ∈ [-T, T]`). -/
theorem exists_vertical_half_line_logDeriv_bound :
    ∃ C_vert : ℝ, 0 < C_vert ∧
      ∀ T : ℝ, 20 ≤ T →
        ∃ σ_half ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / Real.log T),
          (∀ ρ ∈ riemannZetaZeros, |ρ.im| ≤ T + 1 → ρ.re ≠ σ_half) ∧
          ∀ t ∈ Set.Icc (-(T + 1)) (T + 1),
            ‖logDeriv riemannZeta ((σ_half : ℂ) + Complex.I * (t : ℂ))‖ ≤
              C_vert * T * (Real.log T) ^ 3 := by
  refine ⟨100000, by norm_num, fun T hT => ?_⟩
  have hlog20_gt : (5 / 2 : ℝ) < Real.log 20 := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he5 : Real.exp 5 < 20 ^ 2 := by
      have hpow : (Real.exp 1) ^ 5 = Real.exp 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [← hpow]
      have h1 : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.72 : ℝ) ^ 5 < 20 ^ 2 by norm_num]
    have hsq : (Real.exp (5 / 2 : ℝ)) ^ 2 < (20 : ℝ) ^ 2 := by
      have : (Real.exp (5 / 2 : ℝ)) ^ 2 = Real.exp 5 := by
        rw [sq, ← Real.exp_add]
        norm_num
      rwa [this]
    have hexp_lt : Real.exp (5 / 2 : ℝ) < 20 := by
      nlinarith [Real.exp_pos (5 / 2 : ℝ)]
    have hl := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at hl
  have hlogT_gt : (5 / 2 : ℝ) < Real.log T :=
    lt_of_lt_of_le hlog20_gt (Real.log_le_log (by norm_num) hT)
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlog_shift : ∀ u : ℝ, |u| ≤ T + 5 → Real.log (|u| + 20) ≤ 2 * Real.log T := by
    intro u hu
    have hle : |u| + 20 ≤ T ^ 2 := by nlinarith [abs_nonneg u]
    have hl := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  let K : ℕ := ⌈T⌉₊ + 3
  let J : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let fbox : ℤ → Finset ℂ := fun m => (unit_box_riemannZetaZeros_ncard_le (m : ℝ)).1.toFinset
  let F_vert : Finset ℂ := J.biUnion fbox
  have hJ_card : (J.card : ℝ) ≤ 3 * T := by
    have hcard : J.card = 2 * K + 1 := by
      dsimp [J]
      rw [Int.card_Icc]
      omega
    have hK_le : (K : ℝ) ≤ T + 4 := by
      dsimp [K]
      push_cast
      have hceil : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hcr : (J.card : ℝ) = 2 * (K : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  have hF_card : (F_vert.card : ℝ) ≤ 96 * T * Real.log T := by
    have hc : F_vert.card ≤ ∑ m ∈ J, (fbox m).card := Finset.card_biUnion_le
    have hcr : (F_vert.card : ℝ) ≤ ∑ m ∈ J, ((fbox m).card : ℝ) := by exact_mod_cast hc
    have hterm : ∀ m ∈ J, ((fbox m).card : ℝ) ≤ 32 * Real.log T := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_abs : |(m : ℝ)| ≤ T + 5 := by
        have hK_le : (K : ℝ) ≤ T + 4 := by
          dsimp [K]
          push_cast
          have hceil : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
          linarith
        have h1 : -((K : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        have h2 : (m : ℝ) ≤ ((K : ℤ) : ℝ) := by exact_mod_cast hm.2
        rw [Int.cast_natCast] at h1 h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hb := (unit_box_riemannZetaZeros_ncard_le (m : ℝ)).2
      have hcard_eq : (fbox m).card =
          (riemannZetaZeros ∩
            {ρ : ℂ | -(1 / 4 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 11 / 4 ∧ |ρ.im - (m : ℝ)| ≤ 1}).ncard := by
        dsimp [fbox]
        exact (Set.ncard_eq_toFinset_card _ (unit_box_riemannZetaZeros_ncard_le (m : ℝ)).1).symm
      have heq : ((fbox m).card : ℝ) =
          (((riemannZetaZeros ∩
            {ρ : ℂ | -(1 / 4 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 11 / 4 ∧ |ρ.im - (m : ℝ)| ≤ 1}).ncard : ℕ) : ℝ) := by
        exact_mod_cast hcard_eq
      rw [heq]
      linarith [hlog_shift (m : ℝ) hm_abs]
    calc (F_vert.card : ℝ)
        ≤ ∑ m ∈ J, ((fbox m).card : ℝ) := hcr
      _ ≤ ∑ _m ∈ J, (32 * Real.log T) := Finset.sum_le_sum hterm
      _ = (J.card : ℝ) * (32 * Real.log T) := by simp
      _ ≤ (3 * T) * (32 * Real.log T) := mul_le_mul_of_nonneg_right hJ_card (by positivity)
      _ = 96 * T * Real.log T := by ring
  let B_re : Finset ℝ := F_vert.image Complex.re
  have hB_card : (B_re.card : ℝ) ≤ 96 * T * Real.log T := by
    calc (B_re.card : ℝ) ≤ (F_vert.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ 96 * T * Real.log T := hF_card
  let W : ℝ := 1 / Real.log T
  have hW_pos : 0 < W := by dsimp [W]; positivity
  obtain ⟨σ_half, hσ_mem, hσ_avoid⟩ := exists_midpoint_avoiding_finset (a := 1 / 2) hW_pos B_re
  have hσ_hi : σ_half ≤ 9 / 10 := by
    have hW_le : W ≤ 2 / 5 := by
      dsimp [W]
      rw [div_le_div_iff₀ hlogT_pos (by norm_num)]
      linarith
    linarith [hσ_mem.2]
  let d : ℝ := W / (2 * ((B_re.card : ℝ) + 1))
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have h1d_le : 1 / d ≤ 200 * T * (Real.log T) ^ 2 := by
    have h1 : 1 / d = Real.log T * (2 * ((B_re.card : ℝ) + 1)) := by
      dsimp [d, W]
      field_simp [hlogT_pos.ne']
    rw [h1]
    have h2 : 2 * ((B_re.card : ℝ) + 1) ≤ 200 * T * Real.log T := by
      have hTL : (1 : ℝ) ≤ T * Real.log T := by nlinarith
      linarith
    calc Real.log T * (2 * ((B_re.card : ℝ) + 1))
        ≤ Real.log T * (200 * T * Real.log T) :=
          mul_le_mul_of_nonneg_left h2 hlogT_pos.le
      _ = 200 * T * (Real.log T) ^ 2 := by ring
  have hmem_F_vert : ∀ ρ ∈ riemannZetaZeros,
      -(1 / 4 : ℝ) ≤ ρ.re → ρ.re ≤ 11 / 4 → |ρ.im| ≤ T + 5 / 2 → ρ ∈ F_vert := by
    intro ρ hρ hlo hhi him
    let m : ℤ := ⌊ρ.im⌋
    have hm_lo : (m : ℝ) ≤ ρ.im := Int.floor_le ρ.im
    have hm_hi : ρ.im < (m : ℝ) + 1 := Int.lt_floor_add_one ρ.im
    have hm_mem : m ∈ J := by
      rw [Finset.mem_Icc]
      have hceil : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
      have hK_ge : T + 3 ≤ ((K : ℤ) : ℝ) := by
        dsimp [K]
        push_cast
        linarith
      have him' := abs_le.mp him
      have h1 : (-((K : ℤ)) : ℝ) < (m : ℝ) + 1 := by linarith
      have h2 : (m : ℝ) < ((K : ℤ) : ℝ) := by linarith
      have h1z : -(K : ℤ) < m + 1 := by exact_mod_cast h1
      have h2z : m < (K : ℤ) := by exact_mod_cast h2
      omega
    refine Finset.mem_biUnion.mpr ⟨m, hm_mem, ?_⟩
    dsimp [fbox]
    rw [Set.Finite.mem_toFinset]
    exact ⟨hρ, hlo, hhi, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨σ_half, hσ_mem, ?_, ?_⟩
  · intro ρ hρ him heq
    have hmem : ρ ∈ F_vert := hmem_F_vert ρ hρ
      (by linarith [heq, hσ_mem.1]) (by linarith [heq, hσ_hi]) (by linarith)
    have hb : ρ.re ∈ B_re := Finset.mem_image_of_mem Complex.re hmem
    have hd_le := hσ_avoid ρ.re hb
    rw [heq, sub_self, abs_zero] at hd_le
    linarith
  · intro t ht
    let z : ℂ := (σ_half : ℂ) + I * (t : ℂ)
    have hz_re : z.re = σ_half := by simp [z]
    have hz_im : z.im = t := by simp [z]
    have hz_ne1 : z ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      rw [hz_re, one_re] at this
      linarith
    have h1 : ‖logDeriv riemannZeta z‖ ≤
        1 / ‖z - 1‖ + (2 / d + 20) * (9 * Real.log (|z.im| + 20)) := by
      refine norm_logDeriv_riemannZeta_le_of_dist_zeros_half
        (by rw [hz_re]; exact hσ_mem.1) (by rw [hz_re]; linarith) hz_ne1 hd_pos ?_
      intro ρ hρ hlo hhi him
      rw [hz_im] at him
      have hρ_im : |ρ.im| ≤ T + 5 / 2 := by
        have ht_abs : |t| ≤ T + 1 := abs_le.mpr ht
        have hdiff : |ρ.im| - |t| ≤ |ρ.im - t| := abs_sub_abs_le_abs_sub ρ.im t
        linarith
      have hF := hmem_F_vert ρ hρ hlo hhi hρ_im
      have hb : ρ.re ∈ B_re := Finset.mem_image_of_mem Complex.re hF
      calc d ≤ |σ_half - ρ.re| := hσ_avoid ρ.re hb
        _ = |(z - ρ).re| := by simp [hz_re]
        _ ≤ ‖z - ρ‖ := Complex.abs_re_le_norm _
    have hpole : 1 / ‖z - 1‖ ≤ 10 := by
      have hre_ge : (1 / 10 : ℝ) ≤ ‖z - 1‖ := by
        calc (1 / 10 : ℝ) ≤ 1 - σ_half := by linarith
          _ = |σ_half - 1| := by rw [abs_of_nonpos (by linarith)]; ring
          _ = |(z - 1).re| := by simp [hz_re]
          _ ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
      have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 10) hre_ge
      have hten : (1 : ℝ) / (1 / 10 : ℝ) = 10 := by norm_num
      rwa [hten] at hdiv
    have hlog_t : Real.log (|z.im| + 20) ≤ 2 * Real.log T := by
      rw [hz_im]
      exact hlog_shift t (by have := abs_le.mpr ht; linarith)
    have h2d : 2 / d ≤ 400 * T * (Real.log T) ^ 2 := by
      have : 2 / d = 2 * (1 / d) := by ring
      linarith
    have hmul2 : (2 / d + 20) * (9 * Real.log (|z.im| + 20)) ≤
        (400 * T * (Real.log T) ^ 2 + 20) * (9 * (2 * Real.log T)) := by
      have hlog_nn : 0 ≤ 9 * Real.log (|z.im| + 20) := by
        have h20_ge1 : (1 : ℝ) ≤ |z.im| + 20 := by linarith [abs_nonneg z.im]
        exact mul_nonneg (by norm_num) (Real.log_nonneg h20_ge1)
      have hlhs_nn : 0 ≤ 400 * T * (Real.log T) ^ 2 + 20 := by nlinarith
      exact mul_le_mul (by linarith) (by linarith) hlog_nn hlhs_nn
    calc ‖logDeriv riemannZeta z‖
        ≤ 1 / ‖z - 1‖ + (2 / d + 20) * (9 * Real.log (|z.im| + 20)) := h1
      _ ≤ 10 + (400 * T * (Real.log T) ^ 2 + 20) * (9 * (2 * Real.log T)) :=
          add_le_add hpole hmul2
      _ ≤ 100000 * T * (Real.log T) ^ 3 := by
          have hTL2 : (1 : ℝ) ≤ T * (Real.log T) ^ 2 := by nlinarith only [hT, hlogT_gt]
          have hTL3 : (1 : ℝ) ≤ T * (Real.log T) ^ 3 := by nlinarith only [hT, hlogT_gt, hTL2]
          nlinarith only [hTL2, hTL3, hT, hlogT_gt]

/-!
## 3. Rectangle Cauchy Lower Bound (`dslope`), Interval Cauchy–Schwarz & Ordinate Separation
-/

/-- Boundary contour integral around the axis-aligned rectangle `[a, b] × [-L, L]`. -/
def rectBoundaryIntegral (f : ℂ → ℂ) (a b L : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + ((-L : ℝ) : ℂ) * I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (L : ℂ) * I)) +
    I * (∫ y : ℝ in (-L)..L, f ((b : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in (-L)..L, f ((a : ℂ) + (y : ℂ) * I))

private lemma one_le_im_rectBoundaryIntegral_inv {a b L : ℝ}
    (ha : a < 0) (hb : 0 < b) (hbL : b ≤ L) :
    1 ≤ (rectBoundaryIntegral (fun s : ℂ => (1 : ℂ) / s) a b L).im := by
  have hL : 0 < L := lt_of_lt_of_le hb hbL
  have hab : a ≤ b := le_of_lt (lt_trans ha hb)
  have hmLL : -L ≤ L := by linarith
  have hcont_bot : Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + ((-L : ℝ) : ℂ) * I)) := by
    refine Continuous.div continuous_const (by fun_prop) fun x h => ?_
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hcont_top : Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (L : ℂ) * I)) := by
    refine Continuous.div continuous_const (by fun_prop) fun x h => ?_
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hcont_right : Continuous (fun y : ℝ => (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)) := by
    refine Continuous.div continuous_const (by fun_prop) fun y h => ?_
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hcont_left : Continuous (fun y : ℝ => (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)) := by
    refine Continuous.div continuous_const (by fun_prop) fun y h => ?_
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have him_bot : 0 ≤ (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + ((-L : ℝ) : ℂ) * I)).im := by
    have hcomm : (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + ((-L : ℝ) : ℂ) * I)).im =
        ∫ x : ℝ in a..b, ((1 : ℂ) / ((x : ℂ) + ((-L : ℝ) : ℂ) * I)).im :=
      (Complex.imCLM.intervalIntegral_comp_comm
        (hcont_bot.intervalIntegrable (μ := volume) a b)).symm
    rw [hcomm]
    refine intervalIntegral.integral_nonneg hab fun x _ => ?_
    rw [one_div, Complex.inv_im]
    have him_eq : (((x : ℂ) + ((-L : ℝ) : ℂ) * I)).im = -L := by simp
    rw [him_eq, neg_neg]
    exact div_nonneg hL.le (Complex.normSq_nonneg _)
  have him_top : 0 ≤ -(∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + (L : ℂ) * I)).im := by
    have hcomm : (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + (L : ℂ) * I)).im =
        ∫ x : ℝ in a..b, ((1 : ℂ) / ((x : ℂ) + (L : ℂ) * I)).im :=
      (Complex.imCLM.intervalIntegral_comp_comm
        (hcont_top.intervalIntegrable (μ := volume) a b)).symm
    rw [hcomm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hab fun x _ => ?_
    rw [one_div, Complex.inv_im]
    have him_eq : (((x : ℂ) + (L : ℂ) * I)).im = L := by simp
    rw [him_eq, neg_div, neg_neg]
    exact div_nonneg hL.le (Complex.normSq_nonneg _)
  have him_left : 0 ≤ -(I * ∫ y : ℝ in (-L)..L, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)).im := by
    have hmulI : (I * ∫ y : ℝ in (-L)..L, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)).im =
        (∫ y : ℝ in (-L)..L, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)).re := by
      simp [Complex.mul_im]
    have hcomm : (∫ y : ℝ in (-L)..L, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)).re =
        ∫ y : ℝ in (-L)..L, ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm
        (hcont_left.intervalIntegrable (μ := volume) (-L) L)).symm
    rw [hmulI, hcomm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hmLL fun y _ => ?_
    rw [one_div, Complex.inv_re]
    have hre_eq : (((a : ℂ) + (y : ℂ) * I)).re = a := by simp
    rw [hre_eq, ← neg_div]
    exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
  have him_right : 1 ≤ (I * ∫ y : ℝ in (-L)..L, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)).im := by
    have hmulI : (I * ∫ y : ℝ in (-L)..L, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)).im =
        (∫ y : ℝ in (-L)..L, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)).re := by
      simp [Complex.mul_im]
    have hcomm : (∫ y : ℝ in (-L)..L, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)).re =
        ∫ y : ℝ in (-L)..L, ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm
        (hcont_right.intervalIntegrable (μ := volume) (-L) L)).symm
    rw [hmulI, hcomm]
    let fr : ℝ → ℝ := fun y => ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)).re
    have hfr_cont : Continuous fr := Complex.continuous_re.comp hcont_right
    have hfr_eq : ∀ y : ℝ, fr y = b / (b ^ 2 + y ^ 2) := by
      intro y
      change ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)).re = b / (b ^ 2 + y ^ 2)
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      have h1 : (((b : ℂ) + (y : ℂ) * I)).re = b := by simp
      have h2 : (((b : ℂ) + (y : ℂ) * I)).im = y := by simp
      rw [h1, h2]
      ring
    have hfr_nn : ∀ y : ℝ, 0 ≤ fr y := fun y => by rw [hfr_eq]; positivity
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (a := -L) (b := -b) (c := L) (f := fr)
      (hfr_cont.intervalIntegrable (μ := volume) (-L) (-b))
      (hfr_cont.intervalIntegrable (μ := volume) (-b) L)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (a := -b) (b := b) (c := L) (f := fr)
      (hfr_cont.intervalIntegrable (μ := volume) (-b) b)
      (hfr_cont.intervalIntegrable (μ := volume) b L)
    have hleft_nn : 0 ≤ ∫ y : ℝ in (-L)..(-b), fr y :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ => hfr_nn y
    have hright_nn : 0 ≤ ∫ y : ℝ in b..L, fr y :=
      intervalIntegral.integral_nonneg hbL fun y _ => hfr_nn y
    have hmid_ge1 : 1 ≤ ∫ y : ℝ in (-b)..b, fr y := by
      have hmono : ∀ y ∈ Set.Icc (-b) b, 1 / (2 * b) ≤ fr y := by
        intro y hy
        rw [hfr_eq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hy2 : y ^ 2 ≤ b ^ 2 := by nlinarith [hy.1, hy.2]
        nlinarith
      have hint_c : IntervalIntegrable (fun _ : ℝ => 1 / (2 * b)) volume (-b) b :=
        intervalIntegrable_const
      have hle := intervalIntegral.integral_mono_on (by linarith : -b ≤ b)
        hint_c (hfr_cont.intervalIntegrable (μ := volume) (-b) b) hmono
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hval : (b - -b) * (1 / (2 * b)) = 1 := by
        field_simp [hb.ne']
        ring
      linarith
    change 1 ≤ ∫ y : ℝ in (-L)..L, fr y
    linarith
  unfold rectBoundaryIntegral
  simp only [sub_im, add_im]
  linarith

/-- **Rectangle Cauchy Lower Bound via `dslope` (`norm_zero_le_rectBoundaryIntegral_div`):**
If `a < 0 < b ≤ L` and `g : ℂ → ℂ` is holomorphic on an open neighborhood `U` of the closed
rectangle `Icc a b ×ℂ Icc (-L) L`, then `‖g 0‖ ≤ ‖rectBoundaryIntegral (fun z => g z / z) a b L‖`. -/
theorem norm_zero_le_rectBoundaryIntegral_div {g : ℂ → ℂ} {U : Set ℂ} {a b L : ℝ}
    (ha : a < 0) (hb : 0 < b) (hbL : b ≤ L) (hU : IsOpen U)
    (hrect : Icc a b ×ℂ Icc (-L) L ⊆ U) (hg : DifferentiableOn ℂ g U) :
    ‖g 0‖ ≤ ‖rectBoundaryIntegral (fun z => g z / z) a b L‖ := by
  have hL : 0 < L := lt_of_lt_of_le hb hbL
  have hab : a ≤ b := le_of_lt (lt_trans ha hb)
  have hmLL : -L ≤ L := by linarith
  have h0_rect : (0 : ℂ) ∈ Icc a b ×ℂ Icc (-L) L := by
    constructor
    · simp [ha.le, hb.le]
    · simp [hL.le]
  have h0_nhds : U ∈ 𝓝 (0 : ℂ) := hU.mem_nhds (hrect h0_rect)
  have hdslope_U : DifferentiableOn ℂ (dslope g 0) U :=
    (differentiableOn_dslope h0_nhds).mpr hg
  let z₀ : ℂ := (a : ℂ) + ((-L : ℝ) : ℂ) * I
  let w₀ : ℂ := (b : ℂ) + (L : ℂ) * I
  have huIcc_eq : [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]] = Icc a b ×ℂ Icc (-L) L := by
    have hre1 : z₀.re = a := by simp [z₀]
    have hre2 : w₀.re = b := by simp [w₀]
    have him1 : z₀.im = -L := by simp [z₀]
    have him2 : w₀.im = L := by simp [w₀]
    rw [hre1, hre2, him1, him2, Set.uIcc_of_le hab, Set.uIcc_of_le hmLL]
  have hdslope_rect : DifferentiableOn ℂ (dslope g 0)
      ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) := by
    rw [huIcc_eq]
    exact hdslope_U.mono hrect
  have hdslope_int_zero : rectBoundaryIntegral (dslope g 0) a b L = 0 := by
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (dslope g 0) z₀ w₀ hdslope_rect
    have hre1 : z₀.re = a := by simp [z₀]
    have hre2 : w₀.re = b := by simp [w₀]
    have him1 : z₀.im = -L := by simp [z₀]
    have him2 : w₀.im = L := by simp [w₀]
    simpa [rectBoundaryIntegral, hre1, hre2, him1, him2, smul_eq_mul] using hcg
  have hdslope_cont : ContinuousOn (dslope g 0) (Icc a b ×ℂ Icc (-L) L) := by
    rw [← huIcc_eq]
    exact hdslope_rect.continuousOn
  have hdecomp_pt : ∀ z : ℂ, z ≠ 0 → g z / z = dslope g 0 z + g 0 * ((1 : ℂ) / z) := by
    intro z hz
    rw [dslope_of_ne g hz, slope_def_field, sub_zero]
    field_simp [hz]
    ring
  have hseg_eq : ∀ (γ : ℝ → ℂ) (c d : ℝ), c ≤ d →
      Continuous γ →
      (∀ t ∈ Set.Icc c d, γ t ∈ Icc a b ×ℂ Icc (-L) L) →
      (∀ t : ℝ, γ t ≠ 0) →
      (∫ t : ℝ in c..d, g (γ t) / γ t) =
        (∫ t : ℝ in c..d, dslope g 0 (γ t)) +
          g 0 * (∫ t : ℝ in c..d, (1 : ℂ) / γ t) := by
    intro γ c d hcd hγ_cont hγ_mem hγ_ne
    have hcont1 : ContinuousOn (fun t : ℝ => dslope g 0 (γ t)) (Set.uIcc c d) := by
      rw [Set.uIcc_of_le hcd]
      exact hdslope_cont.comp hγ_cont.continuousOn hγ_mem
    have hcont2 : Continuous (fun t : ℝ => (1 : ℂ) / γ t) :=
      Continuous.div continuous_const hγ_cont fun t => hγ_ne t
    have hint1 : IntervalIntegrable (fun t : ℝ => dslope g 0 (γ t)) volume c d :=
      hcont1.intervalIntegrable
    have hint2 : IntervalIntegrable (fun t : ℝ => g 0 * ((1 : ℂ) / γ t)) volume c d :=
      (hcont2.const_mul (g 0)).intervalIntegrable c d
    have hcongr : (∫ t : ℝ in c..d, g (γ t) / γ t) =
        ∫ t : ℝ in c..d, (dslope g 0 (γ t) + g 0 * ((1 : ℂ) / γ t)) :=
      intervalIntegral.integral_congr fun t _ => hdecomp_pt (γ t) (hγ_ne t)
    rw [hcongr, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul]
  have hbot := hseg_eq (fun x : ℝ => (x : ℂ) + ((-L : ℝ) : ℂ) * I) a b hab (by fun_prop)
    (fun x hx => ⟨by simpa using hx, by simp [hmLL]⟩)
    (fun x h => by have := congrArg Complex.im h; simp at this; linarith)
  have htop := hseg_eq (fun x : ℝ => (x : ℂ) + (L : ℂ) * I) a b hab (by fun_prop)
    (fun x hx => ⟨by simpa using hx, by simp [hmLL]⟩)
    (fun x h => by have := congrArg Complex.im h; simp at this; linarith)
  have hright := hseg_eq (fun y : ℝ => (b : ℂ) + (y : ℂ) * I) (-L) L hmLL (by fun_prop)
    (fun y hy => ⟨by simp [hab], by simpa using hy⟩)
    (fun y h => by have := congrArg Complex.re h; simp at this; linarith)
  have hleft := hseg_eq (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) (-L) L hmLL (by fun_prop)
    (fun y hy => ⟨by simp [hab], by simpa using hy⟩)
    (fun y h => by have := congrArg Complex.re h; simp at this; linarith)
  have htotal : rectBoundaryIntegral (fun z => g z / z) a b L =
      rectBoundaryIntegral (dslope g 0) a b L +
        g 0 * rectBoundaryIntegral (fun s => (1 : ℂ) / s) a b L := by
    unfold rectBoundaryIntegral
    rw [hbot, htop, hright, hleft]
    ring
  rw [htotal, hdslope_int_zero, zero_add, norm_mul]
  have him1 := one_le_im_rectBoundaryIntegral_inv ha hb hbL
  have hnorm1 : 1 ≤ ‖rectBoundaryIntegral (fun s => (1 : ℂ) / s) a b L‖ := by
    calc (1 : ℝ) ≤ (rectBoundaryIntegral (fun s => (1 : ℂ) / s) a b L).im := him1
      _ ≤ |(rectBoundaryIntegral (fun s => (1 : ℂ) / s) a b L).im| := le_abs_self _
      _ ≤ ‖rectBoundaryIntegral (fun s => (1 : ℂ) / s) a b L‖ := Complex.abs_im_le_norm _
  calc ‖g 0‖ = ‖g 0‖ * 1 := (mul_one _).symm
    _ ≤ ‖g 0‖ * ‖rectBoundaryIntegral (fun s => (1 : ℂ) / s) a b L‖ :=
        mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg _)

/-- Elementary interval Cauchy–Schwarz inequality for continuous real functions:
for `c ≤ d`, `(∫ y in c..d, h y) ^ 2 ≤ (d - c) * ∫ y in c..d, (h y) ^ 2`. -/
theorem sq_intervalIntegral_le_mul_integral_sq {c d : ℝ} (hcd : c ≤ d) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc c d)) :
    (∫ y : ℝ in c..d, h y) ^ 2 ≤ (d - c) * ∫ y : ℝ in c..d, (h y) ^ 2 := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp
  have hlen : 0 < d - c := sub_pos.mpr hlt
  have huIcc : Set.uIcc c d = Set.Icc c d := Set.uIcc_of_le hcd
  have hcont_u : ContinuousOn h (Set.uIcc c d) := by rwa [huIcc]
  have hint_h : IntervalIntegrable h volume c d := hcont_u.intervalIntegrable
  have hint_h2 : IntervalIntegrable (fun y => (h y) ^ 2) volume c d :=
    (hcont_u.pow 2).intervalIntegrable
  let avg : ℝ := (∫ y : ℝ in c..d, h y) / (d - c)
  have hnn : 0 ≤ ∫ y : ℝ in c..d, ((h y) ^ 2 - 2 * avg * h y + avg ^ 2) := by
    refine intervalIntegral.integral_nonneg hcd fun y _ => ?_
    have : (h y) ^ 2 - 2 * avg * h y + avg ^ 2 = (h y - avg) ^ 2 := by ring
    rw [this]
    exact sq_nonneg _
  have hint_lin : IntervalIntegrable (fun y => 2 * avg * h y) volume c d :=
    hint_h.const_mul (2 * avg)
  have hint_sub : IntervalIntegrable (fun y => (h y) ^ 2 - 2 * avg * h y) volume c d :=
    hint_h2.sub hint_lin
  rw [intervalIntegral.integral_add hint_sub intervalIntegrable_const,
    intervalIntegral.integral_sub hint_h2 hint_lin,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hmul_len := mul_nonneg hlen.le hnn
  have havg_mul : avg * (d - c) = ∫ y : ℝ in c..d, h y := div_mul_cancel₀ _ hlen.ne'
  have hexpand : (d - c) * ((∫ y : ℝ in c..d, (h y) ^ 2) - 2 * avg * (∫ y : ℝ in c..d, h y) +
      (d - c) * avg ^ 2) =
      (d - c) * (∫ y : ℝ in c..d, (h y) ^ 2) - (∫ y : ℝ in c..d, h y) ^ 2 := by
    calc (d - c) * ((∫ y : ℝ in c..d, (h y) ^ 2) - 2 * avg * (∫ y : ℝ in c..d, h y) +
          (d - c) * avg ^ 2)
        = (d - c) * (∫ y : ℝ in c..d, (h y) ^ 2) -
            2 * (avg * (d - c)) * (∫ y : ℝ in c..d, h y) + (avg * (d - c)) ^ 2 := by ring
      _ = (d - c) * (∫ y : ℝ in c..d, (h y) ^ 2) - (∫ y : ℝ in c..d, h y) ^ 2 := by
          rw [havg_mul]; ring
  linarith

/-- Greedy `D`-separated ordinate subset extraction from any finite set `A : Finset ℂ`:
there exists `S ⊆ A` whose ordinates are pairwise separated by `D` and cover `A` within `< D`. -/
theorem exists_im_separated_subset {D : ℝ} (hD : 0 < D) (A : Finset ℂ) :
    ∃ S ⊆ A,
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → D ≤ |x.im - y.im|) ∧
      ∀ z ∈ A, ∃ x ∈ S, |z.im - x.im| < D := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hA
      let A' : Finset ℂ := A.filter (fun z => D ≤ |z.im - x₀.im|)
      have hx₀_not : x₀ ∉ A' := by
        simp [A', not_le_of_gt hD]
      have hsub' : A' ⊆ A := Finset.filter_subset _ A
      have hlt : A'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card ⟨hsub', fun h => hx₀_not (h hx₀)⟩
      obtain ⟨S', hS'_sub, hS'_sep, hS'_cov⟩ := ih A'.card hlt A' rfl
      refine ⟨insert x₀ S', Finset.insert_subset_iff.mpr ⟨hx₀, hS'_sub.trans hsub'⟩, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact False.elim (hxy rfl)
          · have hyA' := hS'_sub hy'
            have hge := (Finset.mem_filter.mp hyA').2
            rwa [abs_sub_comm] at hge
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact (Finset.mem_filter.mp (hS'_sub hx')).2
          · exact hS'_sep x hx' y hy' hxy
      · intro z hz
        by_cases hltD : |z.im - x₀.im| < D
        · exact ⟨x₀, Finset.mem_insert_self x₀ S', hltD⟩
        · obtain ⟨x, hxS', hzx⟩ := hS'_cov z (Finset.mem_filter.mpr ⟨hz, not_lt.mp hltD⟩)
          exact ⟨x, Finset.mem_insert_of_mem hxS', hzx⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-- Sum of integrals of a nonnegative continuous function `F` over pairwise `2 * L`-separated
intervals `[x.im - L, x.im + L] ⊆ [A, B]` is bounded by `∫ u in A..B, F u`. -/
theorem sum_separated_intervalIntegral_le {L A B : ℝ} (hL : 0 < L) (hAB : A ≤ B)
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Icc A B)) (hF_nn : ∀ u ∈ Set.Icc A B, 0 ≤ F u)
    (S : Finset ℂ)
    (hS_sub : ∀ x ∈ S, A ≤ x.im - L ∧ x.im + L ≤ B)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * L ≤ |x.im - y.im|) :
    (∑ x ∈ S, ∫ u : ℝ in (x.im - L)..(x.im + L), F u) ≤ ∫ u : ℝ in A..B, F u := by
  induction hn : S.card generalizing S B with
  | zero =>
    rw [Finset.card_eq_zero.mp hn, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg hAB fun u hu => hF_nn u ⟨hu.1, hu.2⟩
  | succ k ih =>
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x_max, hx_mem, hx_max⟩ := S.exists_max_image Complex.im hS_ne
    let S' : Finset ℂ := S.erase x_max
    have hS'_card : S'.card = k := by
      dsimp [S']
      rw [Finset.card_erase_of_mem hx_mem, hn]
      omega
    obtain ⟨hxA, hxB⟩ := hS_sub x_max hx_mem
    let B' : ℝ := x_max.im - L
    have hAB' : A ≤ B' := hxA
    have hB'x : B' ≤ x_max.im + L := by dsimp [B']; linarith
    have hS'_sub : ∀ y ∈ S', A ≤ y.im - L ∧ y.im + L ≤ B' := by
      intro y hy
      have hyS : y ∈ S := Finset.mem_of_mem_erase hy
      have hy_ne : y ≠ x_max := Finset.ne_of_mem_erase hy
      have hy_le : y.im ≤ x_max.im := hx_max y hyS
      have hsep := hS_sep x_max hx_mem y hyS hy_ne.symm
      rw [abs_of_nonneg (by linarith)] at hsep
      exact ⟨(hS_sub y hyS).1, by dsimp [B']; linarith⟩
    have hS'_sep : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → 2 * L ≤ |x.im - y.im| :=
      fun x hx y hy hxy => hS_sep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
    have hsub_AB' : Set.Icc A B' ⊆ Set.Icc A B :=
      fun u hu => ⟨hu.1, hu.2.trans (hB'x.trans hxB)⟩
    have hih := ih hAB' (hF_cont.mono hsub_AB') (fun u hu => hF_nn u (hsub_AB' hu))
      S' hS'_sub hS'_sep hS'_card
    have hint_sub : ∀ c d : ℝ, A ≤ c → c ≤ d → d ≤ B → IntervalIntegrable F volume c d := by
      intro c d hac hcd hdb
      refine (ContinuousOn.mono hF_cont ?_).intervalIntegrable
      rw [Set.uIcc_of_le hcd]
      exact fun u hu => ⟨le_trans hac hu.1, le_trans hu.2 hdb⟩
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (a := A) (b := B') (c := x_max.im + L)
      (hint_sub A B' le_rfl hAB' (hB'x.trans hxB))
      (hint_sub B' (x_max.im + L) hAB' hB'x hxB)
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (a := A) (b := x_max.im + L) (c := B)
      (hint_sub A (x_max.im + L) le_rfl (hAB'.trans hB'x) hxB)
      (hint_sub (x_max.im + L) B (hAB'.trans hB'x) hxB le_rfl)
    have htail_nn : 0 ≤ ∫ u : ℝ in (x_max.im + L)..B, F u :=
      intervalIntegral.integral_nonneg hxB fun u hu =>
        hF_nn u ⟨le_trans (hAB'.trans hB'x) hu.1, hu.2⟩
    rw [← Finset.add_sum_erase S _ hx_mem]
    change (∫ u : ℝ in B'..(x_max.im + L), F u) +
      (∑ x ∈ S', ∫ u : ℝ in (x.im - L)..(x.im + L), F u) ≤ ∫ u : ℝ in A..B, F u
    linarith

/-!
## 4. General Dirichlet Polynomial Mean-Square & Hardy–Littlewood `Re(w) = 1 / 2` Second Moment
-/

private lemma continuous_sum_finset {ι M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℝ → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun u : ℝ => ∑ i ∈ s, f i u) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t hat ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma norm_integral_exp_I_mul_le {ω A B : ℝ} (hω : ω ≠ 0) :
    ‖∫ u : ℝ in A..B, Complex.exp (I * (u : ℂ) * (ω : ℂ))‖ ≤ 2 / |ω| := by
  have hIω : I * (ω : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  let F : ℝ → ℂ := fun u => Complex.exp (I * (u : ℂ) * (ω : ℂ)) / (I * (ω : ℂ))
  have hderiv : ∀ u ∈ Set.uIcc A B,
      HasDerivAt F (Complex.exp (I * (u : ℂ) * (ω : ℂ))) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ => I * (t : ℂ) * (ω : ℂ)) (I * (ω : ℂ)) u := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.const_mul I).mul_const (ω : ℂ)
      simpa [mul_assoc] using h2
    have hexp := hlin.cexp.div_const (I * (ω : ℂ))
    refine hexp.congr_deriv ?_
    exact mul_div_cancel_right₀ _ hIω
  have hcont_exp : Continuous (fun u : ℝ => Complex.exp (I * (u : ℂ) * (ω : ℂ))) := by fun_prop
  have hint : IntervalIntegrable (fun u : ℝ => Complex.exp (I * (u : ℂ) * (ω : ℂ)))
      volume A B := hcont_exp.intervalIntegrable A B
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [← sub_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hn1 : ∀ t : ℝ, ‖Complex.exp (I * (t : ℂ) * (ω : ℂ))‖ = 1 := by
    intro t
    have hrew : I * (t : ℂ) * (ω : ℂ) = (((t * ω : ℝ) : ℂ) * I) := by push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  calc ‖Complex.exp (I * (B : ℂ) * (ω : ℂ)) - Complex.exp (I * (A : ℂ) * (ω : ℂ))‖ / |ω|
      ≤ (‖Complex.exp (I * (B : ℂ) * (ω : ℂ))‖ +
          ‖Complex.exp (I * (A : ℂ) * (ω : ℂ))‖) / |ω| := by
        gcongr
        exact norm_sub_le _ _
    _ = 2 / |ω| := by rw [hn1 B, hn1 A]; norm_num

private lemma log_sub_log_ge_of_lt_le_two_mul {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hn2 : n ≤ 2 * m) :
    ((n : ℝ) - (m : ℝ)) / (2 * (m : ℝ)) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlt : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hn2_real : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn2
  have hcont : ContinuousOn Real.log (Icc (m : ℝ) (n : ℝ)) := by
    intro y hy
    exact (Real.continuousAt_log (lt_of_lt_of_le hm_pos hy.1).ne').continuousWithinAt
  have hderiv : ∀ y ∈ Ioo (m : ℝ) (n : ℝ), HasDerivAt Real.log y⁻¹ y :=
    fun y hy => Real.hasDerivAt_log (lt_trans hm_pos hy.1).ne'
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope Real.log (fun y => y⁻¹) hlt hcont hderiv
  have hξ_pos : 0 < ξ := lt_trans hm_pos hξ.1
  have hξ_le : ξ ≤ 2 * (m : ℝ) := le_trans hξ.2.le hn2_real
  have hsub_pos : 0 < (n : ℝ) - (m : ℝ) := sub_pos.mpr hlt
  have hEq' : Real.log (n : ℝ) - Real.log (m : ℝ) = ((n : ℝ) - (m : ℝ)) / ξ := by
    have := (div_eq_iff hsub_pos.ne').mp hEq.symm
    rw [inv_mul_eq_div] at this
    exact this
  rw [hEq']
  exact div_le_div_of_nonneg_left hsub_pos.le hξ_pos hξ_le

/-- **General Dirichlet Polynomial Mean-Square Inequality (`integral_norm_sq_dirichletPoly_le`):**
For any coefficients `c : ℕ → ℂ`, `1 ≤ N₁`, and `A ≤ B`, the mean square of
`∑ n ∈ Icc N₁ N₂, c n * n ^ (-u * I)` over `[A, B]` decomposes cleanly into the diagonal term,
the far off-diagonal (`n > 2 * m`) square term, and the near off-diagonal (`m < n ≤ 2 * m`) term. -/
theorem integral_norm_sq_dirichletPoly_le {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (c : ℕ → ℂ)
    {A B : ℝ} (_hAB : A ≤ B) :
    (∫ u : ℝ in A..B,
      ‖∑ n ∈ Finset.Icc N₁ N₂, c n * (n : ℂ) ^ (-((u : ℂ) * I))‖ ^ 2) ≤
      (B - A) * (∑ n ∈ Finset.Icc N₁ N₂, ‖c n‖ ^ 2) +
        4 * (∑ n ∈ Finset.Icc N₁ N₂, ‖c n‖) ^ 2 +
        8 * ∑ m ∈ Finset.Icc N₁ N₂, ∑ n ∈ Finset.Icc (m + 1) (min N₂ (2 * m)),
          ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ))) := by
  let S : Finset ℕ := Finset.Icc N₁ N₂
  have hn_pos : ∀ n ∈ S, 0 < n := by
    intro n hn
    have := (Finset.mem_Icc.mp hn).1
    omega
  have hpow_exp : ∀ n ∈ S, ∀ u : ℝ,
      (n : ℂ) ^ (-((u : ℂ) * I)) = Complex.exp (-I * (u : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
    intro n hn u
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos n hn
    have h0 : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [Complex.cpow_def_of_ne_zero h0, ← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le]
    congr 1
    ring
  let pairTerm : ℕ → ℕ → ℝ → ℝ := fun m n u =>
    ((c m * conj (c n)) *
      Complex.exp (I * (u : ℂ) * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ))).re
  have hexpand : ∀ u : ℝ,
      ‖∑ n ∈ S, c n * (n : ℂ) ^ (-((u : ℂ) * I))‖ ^ 2 =
        ∑ m ∈ S, ∑ n ∈ S, pairTerm m n u := by
    intro u
    let z : ℂ := ∑ n ∈ S, c n * (n : ℂ) ^ (-((u : ℂ) * I))
    have hsq : ‖z‖ ^ 2 = (z * conj z).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
    change ‖z‖ ^ 2 = _
    rw [hsq]
    dsimp [z]
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp [pairTerm]
    congr 1
    rw [hpow_exp m hm u, hpow_exp n hn u, map_mul, ← Complex.exp_conj]
    have hconj_arg : conj (-I * (u : ℂ) * (Real.log (n : ℝ) : ℂ)) =
        I * (u : ℂ) * (Real.log (n : ℝ) : ℂ) := by
      rw [map_mul, map_mul, map_neg, conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [hconj_arg]
    have hmul : (c m * Complex.exp (-I * (u : ℂ) * (Real.log (m : ℝ) : ℂ))) *
        (conj (c n) * Complex.exp (I * (u : ℂ) * (Real.log (n : ℝ) : ℂ))) =
        (c m * conj (c n)) *
          (Complex.exp (-I * (u : ℂ) * (Real.log (m : ℝ) : ℂ)) *
            Complex.exp (I * (u : ℂ) * (Real.log (n : ℝ) : ℂ))) := by ring
    rw [hmul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hcont_pair : ∀ m n : ℕ, Continuous (pairTerm m n) := by
    intro m n
    dsimp [pairTerm]
    fun_prop
  have hint_sum_eq :
      (∫ u : ℝ in A..B, ‖∑ n ∈ S, c n * (n : ℂ) ^ (-((u : ℂ) * I))‖ ^ 2) =
        ∑ m ∈ S, ∑ n ∈ S, ∫ u : ℝ in A..B, pairTerm m n u := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      intro n _
      exact (hcont_pair m n).intervalIntegrable A B
    · intro m _
      have hcs : Continuous (fun u : ℝ => ∑ n ∈ S, pairTerm m n u) :=
        continuous_sum_finset S fun n _ => hcont_pair m n
      exact hcs.intervalIntegrable A B
  rw [hint_sum_eq]
  let nearVal : ℕ → ℕ → ℝ := fun m n =>
    if m < n ∧ n ≤ 2 * m then 4 * ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ))) else 0
  have hpair_le : ∀ m ∈ S, ∀ n ∈ S,
      (∫ u : ℝ in A..B, pairTerm m n u) ≤
        (if m = n then (B - A) * ‖c n‖ ^ 2 else 0) +
          4 * ‖c m‖ * ‖c n‖ + nearVal m n + nearVal n m := by
    intro m hm n hn
    have hnear_nn : ∀ a b : ℕ, 0 ≤ nearVal a b := by
      intro a b
      dsimp [nearVal]
      split_ifs with h
      · have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast h.1
        have hsub : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hlt
        positivity
      · rfl
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · -- Case m < n
      have hne : m ≠ n := hlt.ne
      let ω : ℝ := Real.log (n : ℝ) - Real.log (m : ℝ)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hn_pos m hm
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos n hn
      have hω_pos : 0 < ω := sub_pos.mpr (Real.log_lt_log hm_pos (by exact_mod_cast hlt))
      have hcont_c : Continuous
          (fun u : ℝ => (c m * conj (c n)) * Complex.exp (I * (u : ℂ) * (ω : ℂ))) := by fun_prop
      have hint_c : IntervalIntegrable
          (fun u : ℝ => (c m * conj (c n)) * Complex.exp (I * (u : ℂ) * (ω : ℂ))) volume A B :=
        hcont_c.intervalIntegrable A B
      have hre_pull : (∫ u : ℝ in A..B, pairTerm m n u) =
          ((c m * conj (c n)) * ∫ u : ℝ in A..B, Complex.exp (I * (u : ℂ) * (ω : ℂ))).re := by
        have h1 := Complex.reCLM.intervalIntegral_comp_comm hint_c
        rw [intervalIntegral.integral_const_mul] at h1
        exact h1
      have hraw : (∫ u : ℝ in A..B, pairTerm m n u) ≤ ‖c m‖ * ‖c n‖ * (2 / ω) := by
        rw [hre_pull]
        calc ((c m * conj (c n)) * ∫ u : ℝ in A..B, Complex.exp (I * (u : ℂ) * (ω : ℂ))).re
            ≤ ‖(c m * conj (c n)) * ∫ u : ℝ in A..B, Complex.exp (I * (u : ℂ) * (ω : ℂ))‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ = ‖c m‖ * ‖c n‖ * ‖∫ u : ℝ in A..B, Complex.exp (I * (u : ℂ) * (ω : ℂ))‖ := by
              rw [norm_mul, norm_mul, RCLike.norm_conj]
          _ ≤ ‖c m‖ * ‖c n‖ * (2 / |ω|) :=
              mul_le_mul_of_nonneg_left (norm_integral_exp_I_mul_le hω_pos.ne') (by positivity)
          _ = ‖c m‖ * ‖c n‖ * (2 / ω) := by rw [abs_of_pos hω_pos]
      by_cases hn2 : n ≤ 2 * m
      · have hω_ge := log_sub_log_ge_of_lt_le_two_mul
          (le_trans hN₁ (Finset.mem_Icc.mp hm).1) hlt hn2
        have hlt_r : (m : ℝ) < (n : ℝ) := by exact_mod_cast hlt
        have hsub_pos : 0 < (n : ℝ) - (m : ℝ) := sub_pos.mpr hlt_r
        have hdiv : 2 / ω ≤ 4 * ((m : ℝ) / ((n : ℝ) - (m : ℝ))) := by
          have h1 := one_div_le_one_div_of_le (div_pos hsub_pos (by positivity)) hω_ge
          rw [one_div_div] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (zero_le_two (α := ℝ))
          linarith [show (2 : ℝ) * (1 / ω) = 2 / ω by ring,
            show (2 : ℝ) * (2 * (m : ℝ) / ((n : ℝ) - (m : ℝ))) =
              4 * ((m : ℝ) / ((n : ℝ) - (m : ℝ))) by ring]
        have hle_near : ‖c m‖ * ‖c n‖ * (2 / ω) ≤ nearVal m n := by
          simp only [nearVal, hlt, hn2, and_self, ↓reduceIte]
          have hm1 := mul_le_mul_of_nonneg_left hdiv (mul_nonneg (norm_nonneg (c m)) (norm_nonneg (c n)))
          linarith
        have h4nn : 0 ≤ 4 * ‖c m‖ * ‖c n‖ := by positivity
        have hnmnn := hnear_nn n m
        simp only [hne, ↓reduceIte, zero_add]
        linarith
      · have hn_gt : 2 * (m : ℝ) < (n : ℝ) := by
          have : 2 * m < n := by omega
          exact_mod_cast this
        have hω_ge : (1 / 2 : ℝ) ≤ ω := by
          dsimp [ω]
          rw [← Real.log_div hn_pos.ne' hm_pos.ne']
          have h2_lt : (2 : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hm_pos]
            linarith
          exact half_le_log_two_local.trans (Real.log_le_log zero_lt_two h2_lt)
        have hdiv : 2 / ω ≤ 4 := by
          rw [div_le_iff₀ hω_pos]
          linarith
        have hle_far : ‖c m‖ * ‖c n‖ * (2 / ω) ≤ 4 * ‖c m‖ * ‖c n‖ := by
          have hm1 := mul_le_mul_of_nonneg_left hdiv (mul_nonneg (norm_nonneg (c m)) (norm_nonneg (c n)))
          linarith
        have hmn0 := hnear_nn m n
        have hnm0 := hnear_nn n m
        simp only [hne, ↓reduceIte, zero_add]
        linarith
    · -- Case m = n
      have hdiag : ∀ u : ℝ, pairTerm m m u = ‖c m‖ ^ 2 := by
        intro u
        dsimp [pairTerm]
        rw [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hdiag]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have h4nn : 0 ≤ 4 * ‖c m‖ * ‖c m‖ := by positivity
      have hmm := hnear_nn m m
      simp only [↓reduceIte]
      linarith
    · -- Case n < m (symmetric to m < n)
      have hne : m ≠ n := hgt.ne'
      let ω : ℝ := Real.log (n : ℝ) - Real.log (m : ℝ)
      let ω' : ℝ := Real.log (m : ℝ) - Real.log (n : ℝ)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hn_pos m hm
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos n hn
      have hω'_pos : 0 < ω' := sub_pos.mpr (Real.log_lt_log hn_pos (by exact_mod_cast hgt))
      have hω_abs : |ω| = ω' := by
        have hneg : ω = -ω' := by dsimp [ω, ω']; ring
        rw [hneg, abs_neg, abs_of_pos hω'_pos]
      have hω_ne : ω ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hω_abs
        linarith
      have hcont_c : Continuous
          (fun u : ℝ => (c m * conj (c n)) * Complex.exp (I * (u : ℂ) * (ω : ℂ))) := by fun_prop
      have hint_c : IntervalIntegrable
          (fun u : ℝ => (c m * conj (c n)) * Complex.exp (I * (u : ℂ) * (ω : ℂ))) volume A B :=
        hcont_c.intervalIntegrable A B
      have hre_pull : (∫ u : ℝ in A..B, pairTerm m n u) =
          ((c m * conj (c n)) * ∫ u : ℝ in A..B, Complex.exp (I * (u : ℂ) * (ω : ℂ))).re := by
        have h1 := Complex.reCLM.intervalIntegral_comp_comm hint_c
        rw [intervalIntegral.integral_const_mul] at h1
        exact h1
      have hraw : (∫ u : ℝ in A..B, pairTerm m n u) ≤ ‖c m‖ * ‖c n‖ * (2 / ω') := by
        rw [hre_pull]
        calc ((c m * conj (c n)) * ∫ u : ℝ in A..B, Complex.exp (I * (u : ℂ) * (ω : ℂ))).re
            ≤ ‖(c m * conj (c n)) * ∫ u : ℝ in A..B, Complex.exp (I * (u : ℂ) * (ω : ℂ))‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ = ‖c m‖ * ‖c n‖ * ‖∫ u : ℝ in A..B, Complex.exp (I * (u : ℂ) * (ω : ℂ))‖ := by
              rw [norm_mul, norm_mul, RCLike.norm_conj]
          _ ≤ ‖c m‖ * ‖c n‖ * (2 / |ω|) :=
              mul_le_mul_of_nonneg_left (norm_integral_exp_I_mul_le hω_ne) (by positivity)
          _ = ‖c m‖ * ‖c n‖ * (2 / ω') := by rw [hω_abs]
      by_cases hm2 : m ≤ 2 * n
      · have hω'_ge := log_sub_log_ge_of_lt_le_two_mul
          (le_trans hN₁ (Finset.mem_Icc.mp hn).1) hgt hm2
        have hlt_r : (n : ℝ) < (m : ℝ) := by exact_mod_cast hgt
        have hsub_pos : 0 < (m : ℝ) - (n : ℝ) := sub_pos.mpr hlt_r
        have hdiv : 2 / ω' ≤ 4 * ((n : ℝ) / ((m : ℝ) - (n : ℝ))) := by
          have h1 := one_div_le_one_div_of_le (div_pos hsub_pos (by positivity)) hω'_ge
          rw [one_div_div] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (zero_le_two (α := ℝ))
          linarith [show (2 : ℝ) * (1 / ω') = 2 / ω' by ring,
            show (2 : ℝ) * (2 * (n : ℝ) / ((m : ℝ) - (n : ℝ))) =
              4 * ((n : ℝ) / ((m : ℝ) - (n : ℝ))) by ring]
        have hle_near : ‖c m‖ * ‖c n‖ * (2 / ω') ≤ nearVal n m := by
          simp only [nearVal, hgt, hm2, and_self, ↓reduceIte]
          have hm1 := mul_le_mul_of_nonneg_left hdiv (mul_nonneg (norm_nonneg (c m)) (norm_nonneg (c n)))
          linarith
        have h4nn : 0 ≤ 4 * ‖c m‖ * ‖c n‖ := by positivity
        have hmnnn := hnear_nn m n
        simp only [hne, ↓reduceIte, zero_add]
        linarith
      · have hm_gt : 2 * (n : ℝ) < (m : ℝ) := by
          have : 2 * n < m := by omega
          exact_mod_cast this
        have hω'_ge : (1 / 2 : ℝ) ≤ ω' := by
          dsimp [ω']
          rw [← Real.log_div hm_pos.ne' hn_pos.ne']
          have h2_lt : (2 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
            rw [le_div_iff₀ hn_pos]
            linarith
          exact half_le_log_two_local.trans (Real.log_le_log zero_lt_two h2_lt)
        have hdiv : 2 / ω' ≤ 4 := by
          rw [div_le_iff₀ hω'_pos]
          linarith
        have hle_far : ‖c m‖ * ‖c n‖ * (2 / ω') ≤ 4 * ‖c m‖ * ‖c n‖ := by
          have hm1 := mul_le_mul_of_nonneg_left hdiv (mul_nonneg (norm_nonneg (c m)) (norm_nonneg (c n)))
          linarith
        have hmn0 := hnear_nn m n
        have hnm0 := hnear_nn n m
        simp only [hne, ↓reduceIte, zero_add]
        linarith
  have hsum_le :
      (∑ m ∈ S, ∑ n ∈ S, ∫ u : ℝ in A..B, pairTerm m n u) ≤
        ∑ m ∈ S, ∑ n ∈ S,
          ((if m = n then (B - A) * ‖c n‖ ^ 2 else 0) +
            4 * ‖c m‖ * ‖c n‖ + nearVal m n + nearVal n m) :=
    Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hpair_le m hm n hn
  have hdiag_sum :
      (∑ m ∈ S, ∑ n ∈ S, (if m = n then (B - A) * ‖c n‖ ^ 2 else 0)) =
        (B - A) * ∑ m ∈ S, ‖c m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [hm]
  have hfar_sum :
      (∑ m ∈ S, ∑ n ∈ S, 4 * ‖c m‖ * ‖c n‖) = 4 * (∑ n ∈ S, ‖c n‖) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hnear_symm :
      (∑ m ∈ S, ∑ n ∈ S, nearVal n m) = ∑ m ∈ S, ∑ n ∈ S, nearVal m n :=
    Finset.sum_comm
  have hnear_eq :
      (∑ m ∈ S, ∑ n ∈ S, nearVal m n) =
        ∑ m ∈ S, ∑ n ∈ Finset.Icc (m + 1) (min N₂ (2 * m)),
          4 * ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ))) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    dsimp [nearVal]
    rw [← Finset.sum_filter]
    have hfilt : S.filter (fun n => m < n ∧ n ≤ 2 * m) = Finset.Icc (m + 1) (min N₂ (2 * m)) := by
      ext n
      have hm1 : N₁ ≤ m := (Finset.mem_Icc.mp hm).1
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.le_min]
      omega
    rw [hfilt]
  have hsplit_rhs :
      (∑ m ∈ S, ∑ n ∈ S,
        ((if m = n then (B - A) * ‖c n‖ ^ 2 else 0) +
          4 * ‖c m‖ * ‖c n‖ + nearVal m n + nearVal n m)) =
        (∑ m ∈ S, ∑ n ∈ S, (if m = n then (B - A) * ‖c n‖ ^ 2 else 0)) +
          (∑ m ∈ S, ∑ n ∈ S, 4 * ‖c m‖ * ‖c n‖) +
          (∑ m ∈ S, ∑ n ∈ S, nearVal m n) +
          (∑ m ∈ S, ∑ n ∈ S, nearVal n m) := by
    simp only [Finset.sum_add_distrib]
  rw [hsplit_rhs, hdiag_sum, hfar_sum, hnear_symm, hnear_eq] at hsum_le
  have h8 : 2 * (∑ m ∈ S, ∑ n ∈ Finset.Icc (m + 1) (min N₂ (2 * m)),
      4 * ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ)))) =
      8 * ∑ m ∈ S, ∑ n ∈ Finset.Icc (m + 1) (min N₂ (2 * m)),
        ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  linarith

private lemma sum_Icc_inv_le_one_add_log (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hmaxN : max (1 : ℝ) (N : ℝ) = (N : ℝ) := max_eq_right (by exact_mod_cast hN1)
      have hmaxN1 : max (1 : ℝ) ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by
        push_cast
        exact max_eq_right (by linarith)
      rw [hmaxN] at ih
      rw [hmaxN1, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      have hstep : 1 / ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) := by
        have hlt : (N : ℝ) < (N : ℝ) + 1 := by linarith
        have hcont : ContinuousOn Real.log (Icc (N : ℝ) ((N : ℝ) + 1)) := by
          intro y hy
          exact (Real.continuousAt_log (lt_of_lt_of_le hN_pos hy.1).ne').continuousWithinAt
        have hderiv : ∀ y ∈ Ioo (N : ℝ) ((N : ℝ) + 1), HasDerivAt Real.log y⁻¹ y :=
          fun y hy => Real.hasDerivAt_log (lt_trans hN_pos hy.1).ne'
        obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope Real.log (fun y => y⁻¹) hlt hcont hderiv
        have hsub1 : ((N : ℝ) + 1) - (N : ℝ) = 1 := by ring
        rw [hsub1, div_one] at hEq
        rw [← hEq, ← one_div, Nat.cast_add, Nat.cast_one]
        exact one_div_le_one_div_of_le (lt_trans hN_pos hξ.1) hξ.2.le
      linarith

private lemma sum_Icc_rpow_neg_half_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    rcases eq_or_ne N 0 with rfl | hN
    · norm_num
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      let f : ℝ → ℝ := fun x => 2 * x ^ (1 / 2 : ℝ)
      have hlt : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hcont : ContinuousOn f (Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) :=
        ContinuousOn.const_mul
          ((continuous_id.rpow_const fun _ => Or.inr (by norm_num)).continuousOn) 2
      have hderiv : ∀ x ∈ Ioo (N : ℝ) ((N + 1 : ℕ) : ℝ),
          HasDerivAt f (x ^ (-(1 / 2 : ℝ))) x := by
        intro x hx
        have hx_pos : 0 < x := lt_trans hN_pos hx.1
        have hd := (Real.hasDerivAt_rpow_const (x := x) (p := (1 / 2 : ℝ))
          (Or.inl hx_pos.ne')).const_mul 2
        convert hd using 1
        ring_nf
      obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f (fun x => x ^ (-(1 / 2 : ℝ)))
        hlt hcont hderiv
      have hsub1 : ((N + 1 : ℕ) : ℝ) - (N : ℝ) = 1 := by push_cast; ring
      rw [hsub1, div_one] at hEq
      have hle : ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ξ ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans hN_pos hξ.1) hξ.2.le (by norm_num)
      dsimp [f] at hEq
      linarith

/-- Truncated Möbius polynomial `M_X(w) = ∑ k ∈ Icc 1 X, μ(k) * k ^ (-w)`. -/
def moebiusPoly (X : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 X, ((ArithmeticFunction.moebius k : ℤ) : ℂ) * (k : ℂ) ^ (-w)

/-- `moebiusPoly X` is an entire function on `ℂ`. -/
theorem differentiable_moebiusPoly (X : ℕ) : Differentiable ℂ (moebiusPoly X) := by
  intro w
  unfold moebiusPoly
  refine DifferentiableAt.fun_sum fun k hk => ?_
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
  exact (differentiableAt_id.fun_neg.const_cpow (Or.inl hk0)).const_mul _

/-- Pointwise bound `‖moebiusPoly X (1 / 2 + u * I)‖ ≤ 2 * X ^ (1 / 2)` on the critical line. -/
theorem norm_moebiusPoly_half_le (X : ℕ) (u : ℝ) :
    ‖moebiusPoly X ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
  unfold moebiusPoly
  calc ‖∑ k ∈ Finset.Icc 1 X,
        ((ArithmeticFunction.moebius k : ℤ) : ℂ) * (k : ℂ) ^ (-((1 / 2 : ℂ) + (u : ℂ) * I))‖
      ≤ ∑ k ∈ Finset.Icc 1 X,
          ‖((ArithmeticFunction.moebius k : ℤ) : ℂ) *
            (k : ℂ) ^ (-((1 / 2 : ℂ) + (u : ℂ) * I))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 X, (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
        have hmu : ‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ ≤ 1 := by
          rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hre : (-((1 / 2 : ℂ) + (u : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
        rw [hre]
        calc ‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ * (k : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ 1 * (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hmu (Real.rpow_nonneg hk_pos.le _)
          _ = (k : ℝ) ^ (-(1 / 2 : ℝ)) := one_mul _
    _ ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := sum_Icc_rpow_neg_half_le X

private lemma norm_sum_mul_le_of_antitone_linear_local (w : ℕ → ℝ) (z : ℕ → ℂ) (a b : ℕ) {C : ℝ}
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
      have hsum_ih : (∑ l ∈ Finset.Ico a (a + 1 + m), w l) =
          w (a + m) * ((a + (m + 1) : ℕ) : ℝ) +
            (∑ j ∈ Finset.range m, (w (a + j) - w (a + j + 1)) * ((a + (j + 1) : ℕ) : ℝ)) -
            (a : ℝ) * w a := by
        linarith
      rw [hsum_ih, show a + m + 1 = a + (m + 1) by omega, show a + 1 + m = a + (m + 1) by omega]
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
        have hpull : (∑ j ∈ Finset.range k,
            (w (a + j) - w (a + j + 1)) * (C * ((a + (j + 1) : ℕ) : ℝ))) =
            C * ∑ j ∈ Finset.range k,
              (w (a + j) - w (a + j + 1)) * ((a + (j + 1) : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpull]
        ring
    _ = C * ((a : ℝ) * w a + ∑ n ∈ Finset.Ico a (a + 1 + k), w n) := by rw [htele_lin k]

private lemma norm_riemannZeta_half_sub_fixed_sum_le {U u : ℝ}
    (hU : 16 ≤ U) (hu_lo : U / 2 ≤ u) (hu_hi : u ≤ 5 * U / 2) :
    ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I) -
      ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (n : ℂ) ^ (-((1 / 2 : ℂ) + (u : ℂ) * I))‖ ≤ 120 := by
  let s : ℂ := (1 / 2 : ℂ) + (u : ℂ) * I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = u := by simp [s]
  have hs_pos : 0 < s.re := by rw [hs_re]; norm_num
  have hu_pos : 0 < u := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [hs_im, one_im] at this
    linarith
  let N₁ : ℕ := ⌊U⌋₊
  let M : ℕ := ⌊U ^ 2⌋₊ + 1
  have hN₁_ge : 16 ≤ N₁ := Nat.le_floor hU
  have hU2_lt_M : U ^ 2 < (M : ℝ) := by
    dsimp [M]
    push_cast
    exact Nat.lt_floor_add_one (U ^ 2)
  have hM_le_2U2 : (M : ℝ) ≤ 2 * U ^ 2 := by
    dsimp [M]
    push_cast
    have hfl : (⌊U ^ 2⌋₊ : ℝ) ≤ U ^ 2 := Nat.floor_le (by positivity)
    nlinarith
  have hN₁_le_M : N₁ ≤ M := by
    have : (N₁ : ℝ) < (M : ℝ) := by
      have h1 : (N₁ : ℝ) ≤ U := Nat.floor_le (by positivity)
      nlinarith
    exact_mod_cast this.le
  have hM1 : 1 ≤ M := by omega
  have hEM : ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)‖ ≤ 12 := by
    have hbase := norm_riemannZeta_sub_sum_le hM1 hs_pos hs1
    rw [hs_re] at hbase
    have hs_sub_one : U / 2 ≤ ‖s - 1‖ := by
      calc U / 2 ≤ u := hu_lo
        _ ≤ |u| := le_abs_self u
        _ = |(s - 1).im| := by simp [hs_im]
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
    have hnorm_s : ‖s‖ ≤ 3 * U := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = 1 / 2 + u := by rw [hs_re, hs_im, abs_of_pos (by norm_num), abs_of_pos hu_pos]
        _ ≤ 3 * U := by linarith
    have hM_half : (M : ℝ) ^ (1 - (1 / 2 : ℝ)) ≤ 2 * U := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      calc (M : ℝ) ^ (1 / 2 : ℝ)
          ≤ (4 * U ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) (by linarith) (by norm_num)
        _ = 2 * U := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast U 2, ← Real.rpow_mul (by positivity)]
            norm_num
    have hpole : (M : ℝ) ^ (1 - (1 / 2 : ℝ)) / ‖s - 1‖ ≤ 4 := by
      have hU0 : U ≠ 0 := by linarith
      calc (M : ℝ) ^ (1 - (1 / 2 : ℝ)) / ‖s - 1‖
          ≤ (2 * U) / (U / 2) := div_le_div₀ (by positivity) hM_half (by positivity) hs_sub_one
        _ = 4 := by
            rw [div_div_eq_mul_div, mul_comm (2 * U) 2, ← mul_assoc,
              show (2 : ℝ) * 2 = 4 by norm_num, mul_div_cancel_right₀ 4 hU0]
    have hM_neg_half : (M : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / U := by
      calc (M : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (U ^ 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hU2_lt_M.le (by norm_num)
        _ = 1 / U := by
            rw [← Real.rpow_natCast U 2, ← Real.rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
    have htail : ‖s‖ * (M : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2 : ℝ) ≤ 6 := by
      have hU0 : U ≠ 0 := by linarith
      calc ‖s‖ * (M : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2 : ℝ)
          = 2 * (‖s‖ * (M : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ 2 * ((3 * U) * (1 / U)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hnorm_s hM_neg_half (by positivity) (by positivity)) zero_le_two
        _ = 6 := by rw [one_div, mul_inv_cancel_right₀ hU0]; norm_num
    linarith
  have hsplit_sum : (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) -
      (∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Ico (N₁ + 1) (M + 1), (n : ℂ) ^ (-s) := by
    have hdisj : Disjoint (Finset.Icc 1 N₁) (Finset.Ico (N₁ + 1) (M + 1)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have := (Finset.mem_Icc.mp hn1).2
      have := (Finset.mem_Ico.mp hn2).1
      omega
    have hunion : Finset.Icc 1 N₁ ∪ Finset.Ico (N₁ + 1) (M + 1) = Finset.Icc 1 M := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [← hunion, Finset.sum_union hdisj]
    ring
  have hKL : ‖∑ n ∈ Finset.Ico (N₁ + 1) (M + 1), (n : ℂ) ^ (-s)‖ ≤ 108 := by
    let a : ℕ := N₁ + 1
    let b : ℕ := M + 1
    have ha1 : 1 ≤ a := by dsimp [a]; omega
    have ha_gt : U < (a : ℝ) := by
      dsimp [a, N₁]
      push_cast
      exact Nat.lt_floor_add_one U
    have ha_le_2U : (a : ℝ) ≤ 2 * U := by
      dsimp [a, N₁]
      push_cast
      have : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le (by positivity)
      linarith
    have hrew : (∑ n ∈ Finset.Ico a b, (n : ℂ) ^ (-s)) =
        ∑ n ∈ Finset.Ico a b,
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            expPhase (-(u / (2 * Real.pi)) * Real.log n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have h := natCast_cpow_neg_eq hn1 s
      simpa [hs_re, hs_im] using h
    rw [hrew]
    have hexp_tail : ∀ m : ℕ, a < m → m ≤ b →
        ‖∑ n ∈ Finset.Ico a m, expPhase (-(u / (2 * Real.pi)) * Real.log n)‖ ≤
          (4 * Real.pi / U) * (m : ℝ) := by
      intro m ham _
      rw [norm_sum_expPhase_neg_im_eq]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      let lam : ℝ := u / (2 * Real.pi * (m : ℝ))
      have hlam0 : 0 < lam := by dsimp [lam]; positivity
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hupper_a : u / (2 * Real.pi * (a : ℝ)) < 1 / 2 := by
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hu_hi, ha_gt, hpi3, hU]
      have hlam_le_a : lam ≤ u / (2 * Real.pi * (a : ℝ)) := by
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        have hle : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham.le
        dsimp [lam]
        gcongr
      have hlam1 : lam ≤ 1 / 2 := le_of_lt (lt_of_le_of_lt hlam_le_a hupper_a)
      let g : ℕ → ℝ := fun n => (u / (2 * Real.pi)) * Real.log n
      have hanti : ∀ n, a ≤ n → n + 3 ≤ m → g (n + 2) - g (n + 1) ≤ g (n + 1) - g n := by
        intro n hn_a _
        dsimp [g]
        rw [← mul_sub, ← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
        have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 2 by omega)
        rw [← Real.log_div hn2.ne' hn1.ne', ← Real.log_div hn1.ne' hn0.ne']
        refine Real.log_le_log (div_pos hn2 hn1) ?_
        rw [div_le_div_iff₀ hn1 hn0]
        push_cast
        nlinarith
      have hlog_step : ∀ n : ℕ, 1 ≤ n →
          1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ∧
            Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
        intro n hn_ge1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
        have hcont : ContinuousOn Real.log (Icc (n : ℝ) ((n : ℝ) + 1)) := by
          intro y hy
          exact (Real.continuousAt_log (lt_of_lt_of_le hn_pos hy.1).ne').continuousWithinAt
        have hderiv : ∀ y ∈ Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt Real.log y⁻¹ y :=
          fun y hy => Real.hasDerivAt_log (lt_trans hn_pos hy.1).ne'
        obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope Real.log (fun y => y⁻¹)
          (by linarith) hcont hderiv
        have hdiff : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = 1 / ξ := by
          have h1 : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
          rw [h1, div_one] at hEq
          rw [← hEq, one_div]
        rw [hdiff]
        exact ⟨one_div_le_one_div_of_le (lt_trans hn_pos hξ.1) hξ.2.le,
          one_div_le_one_div_of_le hn_pos hξ.1.le⟩
      have hbound : ∀ n, a ≤ n → n + 1 < m →
          lam ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ 1 - lam := by
        intro n hn1 hn2
        obtain ⟨hL_step, hU_step⟩ := hlog_step n (le_trans ha1 hn1)
        have hgd : g (n + 1) - g n =
            (u / (2 * Real.pi)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
          dsimp [g]
          push_cast
          ring
        rw [hgd]
        constructor
        · have hn1_le_m : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hn2.le
          calc lam = (u / (2 * Real.pi)) * (1 / (m : ℝ)) := by dsimp [lam]; ring
            _ ≤ (u / (2 * Real.pi)) * (1 / ((n : ℝ) + 1)) := by gcongr
            _ ≤ (u / (2 * Real.pi)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by gcongr
        · have ha_le_n : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
          calc (u / (2 * Real.pi)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
              ≤ (u / (2 * Real.pi)) * (1 / (n : ℝ)) := by gcongr
            _ ≤ (u / (2 * Real.pi)) * (1 / (a : ℝ)) := by gcongr
            _ = u / (2 * Real.pi * (a : ℝ)) := by ring
            _ ≤ 1 / 2 := le_of_lt hupper_a
            _ ≤ 1 - lam := by linarith
      have hkl := norm_sum_exp_le_of_antitone_diff g a m hlam0 hlam1 hanti hbound
      have hjord := two_div_sin_pi_mul_le_one_div hlam0 hlam1
      have hinv : 1 / lam ≤ (4 * Real.pi / U) * (m : ℝ) := by
        have h1 : 1 / lam = (2 * Real.pi / u) * (m : ℝ) := by
          dsimp [lam]
          field_simp [hu_pos.ne', Real.pi_pos.ne', hm_pos.ne']
        rw [h1]
        have h2 : 2 * Real.pi / u ≤ 4 * Real.pi / U := by
          have : 2 * Real.pi / (U / 2) = 4 * Real.pi / U := by ring
          rw [← this]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hu_lo
        exact mul_le_mul_of_nonneg_right h2 hm_pos.le
      have hkl_le : ‖∑ n ∈ Finset.Ico a m, expPhase ((u / (2 * Real.pi)) * Real.log n)‖ ≤
          1 / lam := by
        simpa [expPhase, g] using hkl.trans hjord
      rw [abs_of_pos hu_pos]
      exact hkl_le.trans hinv
    have hlin := norm_sum_mul_le_of_antitone_linear_local
      (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ)))
      (fun n => expPhase (-(u / (2 * Real.pi)) * Real.log n))
      a b (C := 4 * Real.pi / U) (by positivity)
      (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n hn _ => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        exact Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_succ n) (by norm_num))
      hexp_tail
    have ha_term : (a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * U := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      calc (a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ))
          = (a : ℝ) ^ (1 : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = (a : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add ha_pos]; norm_num
        _ ≤ (a : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha1) (by norm_num)
        _ ≤ 2 * U := by rw [Real.rpow_one]; exact ha_le_2U
    have hsum_term : (∑ n ∈ Finset.Ico a b, (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 4 * U := by
      have hsub_Icc : Finset.Ico a b ⊆ Finset.Icc 1 M := by
        intro n hn
        simp only [Finset.mem_Ico, Finset.mem_Icc, a, b] at hn ⊢
        omega
      calc (∑ n ∈ Finset.Ico a b, (n : ℝ) ^ (-(1 / 2 : ℝ)))
          ≤ ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ => by positivity
        _ ≤ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := sum_Icc_rpow_neg_half_le M
        _ ≤ 2 * (4 * U ^ 2) ^ (1 / 2 : ℝ) := by
            gcongr
            linarith
        _ = 4 * U := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast U 2, ← Real.rpow_mul (by positivity)]
            norm_num
            ring
    have hpi4 : 4 * Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
    have hU0 : U ≠ 0 := by linarith
    calc ‖∑ n ∈ Finset.Ico a b,
            (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              expPhase (-(u / (2 * Real.pi)) * Real.log n)‖
        ≤ (4 * Real.pi / U) *
            ((a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) +
              ∑ n ∈ Finset.Ico a b, (n : ℝ) ^ (-(1 / 2 : ℝ))) := hlin
      _ ≤ (16 / U) * (2 * U + 4 * U) := by
          refine mul_le_mul ?_ (add_le_add ha_term hsum_term) (by positivity) (by positivity)
          gcongr
      _ = 96 := by
          rw [show 2 * U + 4 * U = 6 * U by ring, div_mul_eq_mul_div,
            show (16 : ℝ) * (6 * U) = 96 * U by ring, mul_div_cancel_right₀ 96 hU0]
      _ ≤ 108 := by norm_num
  have hdecomp : riemannZeta s - (∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-s)) =
      (riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) +
        ((∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-s)) := by
    ring
  change ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-s)‖ ≤ 120
  rw [hdecomp, hsplit_sum]
  exact (norm_add_le _ _).trans (by linarith only [hEM, hKL])

private lemma sum_Icc_shifted_inv_le (m K : ℕ) :
    (∑ n ∈ Finset.Icc (m + 1) (m + K), (1 : ℝ) / (((n - m : ℕ) : ℝ))) =
      ∑ h ∈ Finset.Icc 1 K, (1 : ℝ) / (h : ℝ) := by
  induction K with
  | zero =>
    have h1 : Finset.Icc (m + 1) (m + 0) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h1]
    simp
  | succ K ih =>
    rw [show m + (K + 1) = (m + K) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : m + 1 ≤ (m + K) + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), ih,
      show (m + K + 1) - m = K + 1 by omega]

/-- **Hardy–Littlewood Second Moment of `riemannZeta` on `Re(w) = 1 / 2`:**
For `U ≥ Real.exp 20` and `L = Real.log U`,
`∫ u in (U - L)..(2 * U + L), ‖riemannZeta (1 / 2 + u * I)‖ ^ 2 ≤ 70000 * U * L`. -/
theorem integral_norm_sq_riemannZeta_half_le {U : ℝ} (hU : Real.exp 20 ≤ U) :
    (∫ u : ℝ in (U - Real.log U)..(2 * U + Real.log U),
      ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2) ≤ 70000 * U * Real.log U := by
  set L : ℝ := Real.log U
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.exp_pos 20) hU
  have hL_ge20 : 20 ≤ L := by
    have hl := Real.log_le_log (Real.exp_pos 20) hU
    rwa [Real.log_exp] at hl
  have hL_le_halfU : L ≤ U / 2 := by
    have h1 : 1 + L / 2 ≤ Real.exp (L / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (L / 2)
    have h2 : (1 + L / 2) ^ 2 ≤ U := by
      have hsq : (Real.exp (L / 2)) ^ 2 = U := by
        rw [sq, ← Real.exp_add, show L / 2 + L / 2 = L by ring, Real.exp_log hU_pos]
      rw [← hsq]
      exact pow_le_pow_left₀ (by positivity) h1 2
    nlinarith only [h2, hL_ge20]
  have hU_ge16 : 16 ≤ U := by linarith
  set A : ℝ := U - L
  set B : ℝ := 2 * U + L
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hlen_le : B - A ≤ 2 * U := by dsimp [A, B]; linarith
  let N₁ : ℕ := ⌊U⌋₊
  have hN₁_ge1 : 1 ≤ N₁ := Nat.le_floor (by norm_num; linarith)
  have hN₁_le_U : (N₁ : ℝ) ≤ U := Nat.floor_le hU_pos.le
  let P : ℝ → ℂ := fun u => ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-((1 / 2 : ℂ) + (u : ℂ) * I))
  have hP_rewrite : ∀ u : ℝ,
      P u = ∑ n ∈ Finset.Icc 1 N₁,
        (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-((u : ℂ) * I)) := by
    intro u
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : -((1 / 2 : ℂ) + (u : ℂ) * I) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (-((u : ℂ) * I)) := by
      push_cast; ring
    rw [hadd, Complex.cpow_add _ _ hn0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow hn_pos.le]
  have hcont_zeta : ContinuousOn
      (fun u : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2) (Set.Icc A B) := by
    refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
    intro u hu
    obtain ⟨huA, _⟩ := hu
    have hu_pos : 0 < u := by dsimp [A] at huA; linarith
    have hne1 : ((1 / 2 : ℂ) + (u : ℂ) * I) ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    have hlin_cont : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) := by fun_prop
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I)
      (differentiableAt_riemannZeta hne1).continuousAt hlin_cont.continuousAt).continuousWithinAt
  have hcont_P : Continuous (fun u : ℝ => ‖P u‖ ^ 2) := by
    simp_rw [hP_rewrite]
    refine Continuous.pow (Continuous.norm (continuous_sum_finset _ fun n hn => ?_)) 2
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    refine Continuous.mul continuous_const ?_
    have h1 : Continuous (fun u : ℝ => -((u : ℂ) * I) * Complex.log (n : ℂ)) := by fun_prop
    refine h1.cexp.congr fun u => ?_
    rw [Complex.cpow_def_of_ne_zero hn0, mul_comm]
  have hpt : ∀ u ∈ Set.Icc A B,
      ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2 ≤ 2 * ‖P u‖ ^ 2 + 28800 := by
    intro u hu
    obtain ⟨huA, huB⟩ := hu
    have hu_lo : U / 2 ≤ u := by dsimp [A] at huA; linarith
    have hu_hi : u ≤ 5 * U / 2 := by dsimp [B] at huB; linarith
    have herr : ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I) - P u‖ ≤ 120 :=
      norm_riemannZeta_half_sub_fixed_sum_le hU_ge16 hu_lo hu_hi
    have htri : ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ≤ ‖P u‖ + 120 := by
      have h1 := norm_le_norm_sub_add (riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I)) (P u)
      linarith only [h1, herr]
    have hnn := norm_nonneg (riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I))
    have hsq1 : ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2 ≤ (‖P u‖ + 120) ^ 2 :=
      pow_le_pow_left₀ hnn htri 2
    nlinarith only [hsq1, sq_nonneg (‖P u‖ - 120)]
  have hint_P_bound : (∫ u : ℝ in A..B, ‖P u‖ ^ 2) ≤ 40 * U * L := by
    let c : ℕ → ℂ := fun n => (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    have hcn : ∀ n ∈ Finset.Icc 1 N₁, ‖c n‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro n _
      dsimp [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have hP_eq : (∫ u : ℝ in A..B, ‖P u‖ ^ 2) =
        ∫ u : ℝ in A..B, ‖∑ n ∈ Finset.Icc 1 N₁, c n * (n : ℂ) ^ (-((u : ℂ) * I))‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hP_rewrite u]
    rw [hP_eq]
    have hbase := integral_norm_sq_dirichletPoly_le (N₁ := 1) (N₂ := N₁) le_rfl c hAB
    have hdiag : (B - A) * (∑ n ∈ Finset.Icc 1 N₁, ‖c n‖ ^ 2) ≤ 4 * U * L := by
      have hsum_sq : (∑ n ∈ Finset.Icc 1 N₁, ‖c n‖ ^ 2) ≤ 2 * L := by
        have heq : (∑ n ∈ Finset.Icc 1 N₁, ‖c n‖ ^ 2) =
            ∑ n ∈ Finset.Icc 1 N₁, (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          rw [hcn n hn, sq, ← Real.rpow_add hn_pos,
            show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
        rw [heq]
        have h1 := sum_Icc_inv_le_one_add_log N₁
        have hmax : max (1 : ℝ) (N₁ : ℝ) = (N₁ : ℝ) := max_eq_right (by exact_mod_cast hN₁_ge1)
        rw [hmax] at h1
        have hlogN : Real.log (N₁ : ℝ) ≤ L :=
          Real.log_le_log (by exact_mod_cast hN₁_ge1) hN₁_le_U
        linarith
      calc (B - A) * (∑ n ∈ Finset.Icc 1 N₁, ‖c n‖ ^ 2)
          ≤ (2 * U) * (2 * L) :=
            mul_le_mul hlen_le hsum_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 4 * U * L := by ring
    have hfar : 4 * (∑ n ∈ Finset.Icc 1 N₁, ‖c n‖) ^ 2 ≤ 16 * U := by
      have hsum_c : (∑ n ∈ Finset.Icc 1 N₁, ‖c n‖) ≤ 2 * U ^ (1 / 2 : ℝ) := by
        calc (∑ n ∈ Finset.Icc 1 N₁, ‖c n‖)
            = ∑ n ∈ Finset.Icc 1 N₁, (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Finset.sum_congr rfl fun n hn => hcn n hn
          _ ≤ 2 * (N₁ : ℝ) ^ (1 / 2 : ℝ) := sum_Icc_rpow_neg_half_le N₁
          _ ≤ 2 * U ^ (1 / 2 : ℝ) := by gcongr
      have hsq_c : (∑ n ∈ Finset.Icc 1 N₁, ‖c n‖) ^ 2 ≤ (2 * U ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum_c 2
      have hU_sq : (2 * U ^ (1 / 2 : ℝ)) ^ 2 = 4 * U := by
        rw [mul_pow, sq (U ^ (1 / 2 : ℝ)), ← Real.rpow_add hU_pos]
        norm_num
      linarith
    have hnear : 8 * (∑ m ∈ Finset.Icc 1 N₁, ∑ n ∈ Finset.Icc (m + 1) (min N₁ (2 * m)),
        ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ)))) ≤ 16 * U * L := by
      have hinner : ∀ m ∈ Finset.Icc 1 N₁,
          (∑ n ∈ Finset.Icc (m + 1) (min N₁ (2 * m)),
            ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ)))) ≤ 2 * L := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hterm : ∀ n ∈ Finset.Icc (m + 1) (min N₁ (2 * m)),
            ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ))) ≤
              (1 : ℝ) / (((n - m : ℕ) : ℝ)) := by
          intro n hn
          have hmn1 : m + 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_le : n ≤ N₁ := le_trans (Finset.mem_Icc.mp hn).2 (min_le_left _ _)
          have hn_mem : n ∈ Finset.Icc 1 N₁ := Finset.mem_Icc.mpr ⟨by omega, hn_le⟩
          rw [hcn m hm, hcn n hn_mem]
          have hcn_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast (show m ≤ n by omega)) (by norm_num)
          have hmm : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) = 1 := by
            rw [← Real.rpow_add hm_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
              Real.rpow_neg_one, inv_mul_cancel₀ hm_pos.ne']
          have hcast_sub : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) :=
            Nat.cast_sub (by omega)
          have hsub_pos : 0 < (n : ℝ) - (m : ℝ) := by
            rw [← hcast_sub]
            exact_mod_cast (show 0 < n - m by omega)
          rw [hcast_sub]
          calc (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
                ((m : ℝ) / ((n : ℝ) - (m : ℝ)))
              ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
                  ((m : ℝ) / ((n : ℝ) - (m : ℝ))) := by gcongr
            _ = ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ)) /
                  ((n : ℝ) - (m : ℝ)) := by ring
            _ = 1 / ((n : ℝ) - (m : ℝ)) := by rw [hmm]
        have hsub_shift : Finset.Icc (m + 1) (min N₁ (2 * m)) ⊆ Finset.Icc (m + 1) (m + N₁) := by
          intro n hn
          rw [Finset.mem_Icc] at hn ⊢
          have hle : n ≤ N₁ := le_trans hn.2 (min_le_left _ _)
          omega
        calc (∑ n ∈ Finset.Icc (m + 1) (min N₁ (2 * m)),
              ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ))))
            ≤ ∑ n ∈ Finset.Icc (m + 1) (min N₁ (2 * m)), (1 : ℝ) / (((n - m : ℕ) : ℝ)) :=
              Finset.sum_le_sum hterm
          _ ≤ ∑ n ∈ Finset.Icc (m + 1) (m + N₁), (1 : ℝ) / (((n - m : ℕ) : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_shift fun _ _ _ => by positivity
          _ = ∑ h ∈ Finset.Icc 1 N₁, (1 : ℝ) / (h : ℝ) := sum_Icc_shifted_inv_le m N₁
          _ ≤ 1 + Real.log (max 1 (N₁ : ℝ)) := sum_Icc_inv_le_one_add_log N₁
          _ ≤ 2 * L := by
              rw [max_eq_right (by exact_mod_cast hN₁_ge1)]
              have hlogN : Real.log (N₁ : ℝ) ≤ L :=
                Real.log_le_log (by exact_mod_cast hN₁_ge1) hN₁_le_U
              linarith
      calc 8 * (∑ m ∈ Finset.Icc 1 N₁, ∑ n ∈ Finset.Icc (m + 1) (min N₁ (2 * m)),
            ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ))))
          ≤ 8 * (∑ _m ∈ Finset.Icc 1 N₁, (2 * L)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by norm_num)
        _ = 8 * ((N₁ : ℝ) * (2 * L)) := by simp
        _ ≤ 8 * (U * (2 * L)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hN₁_le_U (by positivity)) (by norm_num)
        _ = 16 * U * L := by ring
    have hU_le_UL : 16 * U ≤ 20 * U * L := by nlinarith only [hU_pos, hL_ge20]
    linarith only [hbase, hdiag, hfar, hnear, hU_le_UL]
  have hint_z : IntervalIntegrable
      (fun u : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2) volume A B :=
    (by rwa [Set.uIcc_of_le hAB] : ContinuousOn _ (Set.uIcc A B)).intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun u : ℝ => 2 * ‖P u‖ ^ 2 + 28800) volume A B :=
    ((hcont_P.const_mul 2).add continuous_const).intervalIntegrable A B
  have hmono := intervalIntegral.integral_mono_on hAB hint_z hint_rhs hpt
  rw [intervalIntegral.integral_add ((hcont_P.const_mul 2).intervalIntegrable A B)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hconst_le : (B - A) * 28800 ≤ 57600 * U := by nlinarith only [hlen_le, hU_pos]
  nlinarith only [hmono, hint_P_bound, hconst_le, hU_pos, hL_ge20]

/-!
## 4B. Divisor Fourth-Power Bound & `Re(w) = 1 + 1 / log U` Mollifier Mean-Square
-/

private lemma sum_Icc_rpow_neg_le_zeta (K : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    (∑ x ∈ Finset.Icc 1 K, (x : ℝ) ^ (-σ)) ≤ 2 + 1 / (σ - 1) := by
  have hsum_real : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ σ) := by
    have h1 : Summable (fun m : ℕ => 1 / (m : ℝ) ^ σ) :=
      Real.summable_one_div_nat_rpow.mpr hσ
    exact ((summable_nat_add_iff 1).mpr h1).congr fun m => by push_cast; rfl
  have hrange : (∑ x ∈ Finset.Icc 1 K, (x : ℝ) ^ (-σ)) =
      ∑ m ∈ Finset.range K, 1 / ((m : ℝ) + 1) ^ σ := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), Finset.sum_range_succ, ih]
      congr 1
      have hpos : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
      push_cast
      rw [Real.rpow_neg hpos, one_div]
  have hle_tsum : (∑ m ∈ Finset.range K, 1 / ((m : ℝ) + 1) ^ σ) ≤
      ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ σ :=
    hsum_real.sum_le_tsum (Finset.range K) fun _ _ => by positivity
  have htsum_eq : (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ σ) = ‖riemannZeta (σ : ℂ)‖ := by
    have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (σ : ℂ)) (by simpa using hσ)
    have hterm : ∀ m : ℕ,
        (1 : ℂ) / ((m : ℂ) + 1) ^ (σ : ℂ) = ((1 / ((m : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
      intro m
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hcast : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_cpow hm_nn]
      push_cast
      rfl
    have hnn : 0 ≤ ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ σ := tsum_nonneg fun _ => by positivity
    rw [hzeta, tsum_congr hterm, ← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hzeta_le : ‖riemannZeta (σ : ℂ)‖ ≤ 2 + 1 / (σ - 1) := by
    simpa using norm_riemannZeta_le_of_one_lt_re (s := (σ : ℂ)) (by simpa using hσ)
  rw [hrange]
  exact hle_tsum.trans (htsum_eq.le.trans hzeta_le)

/-- **Elementary `gcd`/`lcm` Divisor-Square Bound (`sum_Icc_divisors_card_sq_rpow_le`):**
For every `K : ℕ` and every `1 < σ`,
`∑ n ∈ Icc 1 K, d(n) ^ 2 * n ^ (-σ) ≤ (2 + 1 / (σ - 1)) ^ 4`, proved via the elementary injection
`(n, (a, b)) ↦ (gcd(a, b), a / gcd(a, b), b / gcd(a, b), n / lcm(a, b))`. -/
theorem sum_Icc_divisors_card_sq_rpow_le (K : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    (∑ n ∈ Finset.Icc 1 K, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-σ)) ≤
      (2 + 1 / (σ - 1)) ^ 4 := by
  let S : Finset ℕ := Finset.Icc 1 K
  let Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (S ×ˢ S) ×ˢ (S ×ˢ S)
  let prod4 : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun q => q.1.1 * q.1.2 * q.2.1 * q.2.2
  let SigmaSet : Finset (Σ _n : ℕ, ℕ × ℕ) := S.sigma (fun n => n.divisors ×ˢ n.divisors)
  let φ : (Σ _n : ℕ, ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun p =>
    let g := Nat.gcd p.2.1 p.2.2
    ((g, p.2.1 / g), (p.2.2 / g, p.1 / Nat.lcm p.2.1 p.2.2))
  have hφ_props : ∀ p ∈ SigmaSet,
      φ p ∈ Q ∧ prod4 (φ p) = p.1 ∧
        (φ p).1.1 * (φ p).1.2 = p.2.1 ∧ (φ p).1.1 * (φ p).2.1 = p.2.2 := by
    intro p hp
    rcases p with ⟨n, a, b⟩
    simp only [SigmaSet, Finset.mem_sigma, Finset.mem_product, Nat.mem_divisors] at hp
    obtain ⟨hnS, ⟨ha_dvd, hn0⟩, ⟨hb_dvd, _⟩⟩ := hp
    obtain ⟨hn1, hnK⟩ := Finset.mem_Icc.mp hnS
    have hn_pos : 0 < n := by omega
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd hn_pos
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb_dvd hn_pos
    have ha_le : a ≤ n := Nat.le_of_dvd hn_pos ha_dvd
    have hb_le : b ≤ n := Nat.le_of_dvd hn_pos hb_dvd
    set g : ℕ := Nat.gcd a b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
    have hg_a : g ∣ a := Nat.gcd_dvd_left a b
    have hg_b : g ∣ b := Nat.gcd_dvd_right a b
    have hga_eq : g * (a / g) = a := Nat.mul_div_cancel' hg_a
    have hgb_eq : g * (b / g) = b := Nat.mul_div_cancel' hg_b
    have hg_le : g ≤ a := Nat.le_of_dvd ha_pos hg_a
    have hg_le_b : g ≤ b := Nat.le_of_dvd hb_pos hg_b
    have hag_pos : 0 < a / g := Nat.div_pos hg_le hg_pos
    have hag_le : a / g ≤ a := Nat.div_le_self a g
    have hbg_pos : 0 < b / g := Nat.div_pos hg_le_b hg_pos
    have hbg_le : b / g ≤ b := Nat.div_le_self b g
    have hlcm_dvd : Nat.lcm a b ∣ n := Nat.lcm_dvd ha_dvd hb_dvd
    have hlcm_pos : 0 < Nat.lcm a b := Nat.pos_of_dvd_of_pos hlcm_dvd hn_pos
    have hlcm_le : Nat.lcm a b ≤ n := Nat.le_of_dvd hn_pos hlcm_dvd
    have hlcm_eq_n : Nat.lcm a b * (n / Nat.lcm a b) = n := Nat.mul_div_cancel' hlcm_dvd
    have hnl_pos : 0 < n / Nat.lcm a b := Nat.div_pos hlcm_le hlcm_pos
    have hnl_le : n / Nat.lcm a b ≤ n := Nat.div_le_self n (Nat.lcm a b)
    have hlcm_abg : a * (b / g) = Nat.lcm a b := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (a * (b / g)) = a * (g * (b / g)) := by ring
        _ = a * b := by rw [hgb_eq]
        _ = g * Nat.lcm a b := (Nat.gcd_mul_lcm a b).symm
    have hmemQ : φ ⟨n, (a, b)⟩ ∈ Q := by
      have hφ_eq : φ ⟨n, (a, b)⟩ = ((g, a / g), (b / g, n / Nat.lcm a b)) := rfl
      rw [hφ_eq]
      simp only [Q, S, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hg_pos, hg_le.trans (ha_le.trans hnK)⟩, ⟨hag_pos, hag_le.trans (ha_le.trans hnK)⟩⟩,
        ⟨⟨hbg_pos, hbg_le.trans (hb_le.trans hnK)⟩, ⟨hnl_pos, hnl_le.trans hnK⟩⟩⟩
    have hprod : prod4 (φ ⟨n, (a, b)⟩) = n := by
      dsimp [prod4, φ]
      change g * (a / g) * (b / g) * (n / Nat.lcm a b) = n
      rw [hga_eq, hlcm_abg, hlcm_eq_n]
    exact ⟨hmemQ, hprod, hga_eq, hgb_eq⟩
  have hφ_inj : Set.InjOn φ (SigmaSet : Set (Σ _n : ℕ, ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    obtain ⟨_, hp₁_n, hp₁_a, hp₁_b⟩ := hφ_props p₁ hp₁
    obtain ⟨_, hp₂_n, hp₂_a, hp₂_b⟩ := hφ_props p₂ hp₂
    rcases p₁ with ⟨n₁, a₁, b₁⟩
    rcases p₂ with ⟨n₂, a₂, b₂⟩
    have hn_eq : n₁ = n₂ := by dsimp at hp₁_n hp₂_n; rw [← hp₁_n, ← hp₂_n, heq]
    have ha_eq : a₁ = a₂ := by dsimp at hp₁_a hp₂_a; rw [← hp₁_a, ← hp₂_a, heq]
    have hb_eq : b₁ = b₂ := by dsimp at hp₁_b hp₂_b; rw [← hp₁_b, ← hp₂_b, heq]
    subst hn_eq ha_eq hb_eq
    rfl
  have hlhs_eq : (∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-σ)) =
      ∑ p ∈ SigmaSet, (p.1 : ℝ) ^ (-σ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Finset.card_product, sq]
  have himg_sub : SigmaSet.image φ ⊆ Q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (hφ_props p hp).1
  have hsum_Q : (∑ q ∈ Q, (prod4 q : ℝ) ^ (-σ)) = (∑ x ∈ S, (x : ℝ) ^ (-σ)) ^ 4 := by
    have hpair : (∑ r ∈ S ×ˢ S, ((r.1 * r.2 : ℕ) : ℝ) ^ (-σ)) =
        (∑ x ∈ S, (x : ℝ) ^ (-σ)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    dsimp [Q, prod4]
    have hquad : (∑ q ∈ (S ×ˢ S) ×ˢ (S ×ˢ S),
        ((q.1.1 * q.1.2 * q.2.1 * q.2.2 : ℕ) : ℝ) ^ (-σ)) =
        (∑ r ∈ S ×ˢ S, ((r.1 * r.2 : ℕ) : ℝ) ^ (-σ)) *
          (∑ r ∈ S ×ˢ S, ((r.1 * r.2 : ℕ) : ℝ) ^ (-σ)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun q _ => ?_
      have hm : (q.1.1 * q.1.2 * q.2.1 * q.2.2 : ℕ) = (q.1.1 * q.1.2) * (q.2.1 * q.2.2) := by
        ring
      rw [hm]
      push_cast
      exact Real.mul_rpow (by positivity) (by positivity)
    rw [hquad, hpair]
    ring
  calc (∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-σ))
      = ∑ p ∈ SigmaSet, (p.1 : ℝ) ^ (-σ) := hlhs_eq
    _ = ∑ p ∈ SigmaSet, (prod4 (φ p) : ℝ) ^ (-σ) :=
        Finset.sum_congr rfl fun p hp => by rw [(hφ_props p hp).2.1]
    _ = ∑ q ∈ SigmaSet.image φ, (prod4 q : ℝ) ^ (-σ) :=
        (Finset.sum_image (f := fun q => (prod4 q : ℝ) ^ (-σ)) hφ_inj).symm
    _ ≤ ∑ q ∈ Q, (prod4 q : ℝ) ^ (-σ) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ =>
          Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = (∑ x ∈ S, (x : ℝ) ^ (-σ)) ^ 4 := hsum_Q
    _ ≤ (2 + 1 / (σ - 1)) ^ 4 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (sum_Icc_rpow_neg_le_zeta K hσ) 4

private def mollifierCoeff (M X n : ℕ) : ℤ :=
  ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 = n),
    ArithmeticFunction.moebius p.2

private lemma abs_mollifierCoeff_le_divisors_card (M X n : ℕ) :
    |(mollifierCoeff M X n : ℝ)| ≤ (n.divisors.card : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hempty : (Finset.Icc 1 M ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hmul
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      have : 0 < p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
      omega
    unfold mollifierCoeff
    rw [hempty]
    simp
  · let F := (Finset.Icc 1 M ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 = n)
    have hsub_anti : F ⊆ n.divisorsAntidiagonal := by
      intro p hp
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨(Finset.mem_filter.mp hp).2, hn0⟩
    have hcard_anti : n.divisorsAntidiagonal.card ≤ n.divisors.card := by
      have hinj : Set.InjOn Prod.snd (n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ hsnd
        rw [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
        have hp₂_pos : 0 < p₂.2 := by
          by_contra h0
          have : p₂.2 = 0 := by omega
          rw [this, mul_zero] at hp₂
          exact hp₂.2 hp₂.1.symm
        have hfst : p₁.1 = p₂.1 := by
          apply Nat.eq_of_mul_eq_mul_right hp₂_pos
          rw [← hsnd, hp₁.1, hsnd, hp₂.1]
        exact Prod.ext hfst hsnd
      have hmaps : n.divisorsAntidiagonal.image Prod.snd ⊆ n.divisors := by
        intro d hd
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
        rw [Nat.mem_divisorsAntidiagonal] at hp
        rw [Nat.mem_divisors]
        exact ⟨⟨p.1, by rw [mul_comm, hp.1]⟩, hn0⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hmaps
    have habs_int : |mollifierCoeff M X n| ≤ (F.card : ℤ) := by
      calc |∑ p ∈ F, ArithmeticFunction.moebius p.2|
          ≤ ∑ p ∈ F, |ArithmeticFunction.moebius p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ F, (1 : ℤ) := Finset.sum_le_sum fun p _ => ArithmeticFunction.abs_moebius_le_one
        _ = (F.card : ℤ) := by simp
    have hF_le : F.card ≤ n.divisors.card := (Finset.card_le_card hsub_anti).trans hcard_anti
    have habs_real : |(mollifierCoeff M X n : ℝ)| ≤ (F.card : ℝ) := by exact_mod_cast habs_int
    exact habs_real.trans (by exact_mod_cast hF_le)

private lemma partialZeta_mul_moebiusPoly_sub_one {X M : ℕ} (hX : 1 ≤ X) (hXM : X ≤ M) (w : ℂ) :
    (∑ m ∈ Finset.Icc 1 M, (m : ℂ) ^ (-w)) * moebiusPoly X w - 1 =
      ∑ n ∈ Finset.Icc (X + 1) (M * X), ((mollifierCoeff M X n : ℤ) : ℂ) * (n : ℂ) ^ (-w) := by
  unfold moebiusPoly
  let Pset : Finset (ℕ × ℕ) := Finset.Icc 1 M ×ˢ Finset.Icc 1 X
  have hprod_sum :
      (∑ m ∈ Finset.Icc 1 M, (m : ℂ) ^ (-w)) *
        (∑ k ∈ Finset.Icc 1 X, ((ArithmeticFunction.moebius k : ℤ) : ℂ) * (k : ℂ) ^ (-w)) =
      ∑ p ∈ Pset, ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-w) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow p.1 p.2 (-w)]
    ring
  have hmaps : ∀ p ∈ Pset, p.1 * p.2 ∈ Finset.Icc 1 (M * X) := by
    intro p hp
    simp only [Pset, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    exact ⟨Nat.mul_pos hp.1.1 hp.2.1, Nat.mul_le_mul hp.1.2 hp.2.2⟩
  have hfiber :
      (∑ p ∈ Pset, ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-w)) =
      ∑ n ∈ Finset.Icc 1 (M * X), ((mollifierCoeff M X n : ℤ) : ℂ) * (n : ℂ) ^ (-w) := by
    have h1 :
        (∑ n ∈ Finset.Icc 1 (M * X),
          ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = n),
            ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-w)) =
        ∑ p ∈ Pset, ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-w) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp [hmaps p hp]
    rw [← h1]
    refine Finset.sum_congr rfl fun n _ => ?_
    calc (∑ p ∈ Pset.filter (fun p => p.1 * p.2 = n),
            ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-w))
        = ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = n),
            ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * (n : ℂ) ^ (-w) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ = ((mollifierCoeff M X n : ℤ) : ℂ) * (n : ℂ) ^ (-w) := by
          rw [← Finset.sum_mul, mollifierCoeff, Int.cast_sum]
  rw [hprod_sum, hfiber]
  have hX_le_MX : X ≤ M * X := by
    calc X = 1 * X := (one_mul X).symm
      _ ≤ M * X := Nat.mul_le_mul_right X (le_trans hX hXM)
  have hdisj : Disjoint (Finset.Icc 1 X) (Finset.Icc (X + 1) (M * X)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have := (Finset.mem_Icc.mp hn1).2
    have := (Finset.mem_Icc.mp hn2).1
    omega
  have hunion : Finset.Icc 1 X ∪ Finset.Icc (X + 1) (M * X) = Finset.Icc 1 (M * X) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have hlow_coeff : ∀ n ∈ Finset.Icc 1 X, mollifierCoeff M X n = if n = 1 then 1 else 0 := by
    intro n hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hfilt_eq : Pset.filter (fun p => p.1 * p.2 = n) = n.divisorsAntidiagonal := by
      ext p
      simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Nat.mem_divisorsAntidiagonal]
      constructor
      · intro h
        exact ⟨h.2, by omega⟩
      · rintro ⟨hmul, _⟩
        have hp1_pos : 1 ≤ p.1 := by
          by_contra h0
          have : p.1 = 0 := by omega
          rw [this, zero_mul] at hmul
          omega
        have hp2_pos : 1 ≤ p.2 := by
          by_contra h0
          have : p.2 = 0 := by omega
          rw [this, mul_zero] at hmul
          omega
        have hp1_le : p.1 ≤ n := by
          rw [← hmul]
          exact Nat.le_mul_of_pos_right p.1 hp2_pos
        have hp2_le : p.2 ≤ n := by
          rw [← hmul]
          exact Nat.le_mul_of_pos_left p.2 hp1_pos
        exact ⟨⟨⟨hp1_pos, le_trans hp1_le (le_trans hnX hXM)⟩, ⟨hp2_pos, le_trans hp2_le hnX⟩⟩, hmul⟩
    have hzm : ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * ArithmeticFunction.moebius) n =
        (1 : ArithmeticFunction ℤ) n := by
      rw [ArithmeticFunction.coe_zeta_mul_moebius]
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at hzm
    unfold mollifierCoeff
    dsimp [Pset] at hfilt_eq
    rw [hfilt_eq, ← hzm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx1 : x.1 ≠ 0 := by
      rw [Nat.mem_divisorsAntidiagonal] at hx
      intro h0
      rw [h0, zero_mul] at hx
      exact hx.2 hx.1.symm
    simp [hx1]
  have hlow_sum :
      (∑ n ∈ Finset.Icc 1 X, ((mollifierCoeff M X n : ℤ) : ℂ) * (n : ℂ) ^ (-w)) = 1 := by
    have h1_mem : 1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl, hX⟩
    calc (∑ n ∈ Finset.Icc 1 X, ((mollifierCoeff M X n : ℤ) : ℂ) * (n : ℂ) ^ (-w))
        = ∑ n ∈ Finset.Icc 1 X, (if n = 1 then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hlow_coeff n hn]
          split_ifs with h
          · subst h
            simp
          · simp
      _ = 1 := by simp [h1_mem]
  rw [hlow_sum]
  ring

private lemma one_add_log_mul_rpow_neg_inv_le (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 1 ≤ L) :
    (1 + Real.log (m : ℝ)) * (m : ℝ) ^ (-(1 / L)) ≤ L := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hexp : 1 + Real.log (m : ℝ) / L ≤ (m : ℝ) ^ (1 / L) := by
    rw [Real.rpow_def_of_pos hm_pos, show Real.log (m : ℝ) * (1 / L) = Real.log (m : ℝ) / L by ring]
    simpa [add_comm] using Real.add_one_le_exp (Real.log (m : ℝ) / L)
  have hmul := mul_le_mul_of_nonneg_right hexp
    (mul_nonneg hL_pos.le (Real.rpow_nonneg hm_pos.le (-(1 / L))))
  have hrhs : (m : ℝ) ^ (1 / L) * (L * (m : ℝ) ^ (-(1 / L))) = L := by
    calc (m : ℝ) ^ (1 / L) * (L * (m : ℝ) ^ (-(1 / L)))
        = L * ((m : ℝ) ^ (1 / L) * (m : ℝ) ^ (-(1 / L))) := by ring
      _ = L * (m : ℝ) ^ ((1 / L) + -(1 / L)) := by rw [← Real.rpow_add hm_pos]
      _ = L := by simp
  have hlhs : (1 + Real.log (m : ℝ) / L) * (L * (m : ℝ) ^ (-(1 / L))) =
      (L + Real.log (m : ℝ)) * (m : ℝ) ^ (-(1 / L)) := by
    have : (1 + Real.log (m : ℝ) / L) * L = L + Real.log (m : ℝ) := by
      field_simp [hL_pos.ne']
    calc (1 + Real.log (m : ℝ) / L) * (L * (m : ℝ) ^ (-(1 / L)))
        = ((1 + Real.log (m : ℝ) / L) * L) * (m : ℝ) ^ (-(1 / L)) := by ring
      _ = (L + Real.log (m : ℝ)) * (m : ℝ) ^ (-(1 / L)) := by rw [this]
  rw [hlhs, hrhs] at hmul
  have h1L : (1 + Real.log (m : ℝ)) * (m : ℝ) ^ (-(1 / L)) ≤
      (L + Real.log (m : ℝ)) * (m : ℝ) ^ (-(1 / L)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hm_pos.le _)
  exact h1L.trans hmul

private lemma sum_Icc_rev_shifted_inv_le (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (((n - m : ℕ) : ℝ))) ≤
      ∑ h ∈ Finset.Icc 1 n, (1 : ℝ) / (h : ℝ) := by
  let φ : ℕ → ℕ := fun m => n - m
  have hinj : Set.InjOn φ (Finset.Icc 1 (n - 1) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    dsimp [φ] at heq
    omega
  have hsub : (Finset.Icc 1 (n - 1)).image φ ⊆ Finset.Icc 1 n := by
    intro h hh
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hh
    rw [Finset.mem_Icc] at hm ⊢
    dsimp [φ]
    omega
  calc (∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((φ m : ℕ) : ℝ))
      = ∑ h ∈ (Finset.Icc 1 (n - 1)).image φ, (1 : ℝ) / (h : ℝ) :=
        (Finset.sum_image (f := fun h : ℕ => (1 : ℝ) / (h : ℝ)) hinj).symm
    _ ≤ ∑ h ∈ Finset.Icc 1 n, (1 : ℝ) / (h : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- **Right Vertical Line `Re(w) = 1 + 1 / log U` Mollifier Mean-Square Bound:**
For `U ≥ Real.exp 20`, `L = Real.log U`, `σ₁ = 1 + 1 / L`, and `X = ⌊U⌋₊`,
`∫ u in (U - L)..(2 * U + L), ‖riemannZeta (σ₁ + u * I) * moebiusPoly X (σ₁ + u * I) - 1‖ ^ 2 ≤ 5000 * L ^ 8`. -/
theorem integral_norm_sq_zeta_mul_moebiusPoly_sub_one_le {U : ℝ} (hU : Real.exp 20 ≤ U) :
    (∫ u : ℝ in (U - Real.log U)..(2 * U + Real.log U),
      ‖riemannZeta (((1 + 1 / Real.log U : ℝ) : ℂ) + (u : ℂ) * I) *
        moebiusPoly ⌊U⌋₊ (((1 + 1 / Real.log U : ℝ) : ℂ) + (u : ℂ) * I) - 1‖ ^ 2) ≤
      5000 * (Real.log U) ^ 8 := by
  set L : ℝ := Real.log U
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.exp_pos 20) hU
  have hL_ge20 : 20 ≤ L := by
    have hl := Real.log_le_log (Real.exp_pos 20) hU
    rwa [Real.log_exp] at hl
  have hL_pos : 0 < L := by linarith
  have hU_ge1 : 1 ≤ U := by
    have : (1 : ℝ) ≤ Real.exp 20 := Real.one_le_exp (by norm_num)
    linarith
  set σ₁ : ℝ := 1 + 1 / L
  have hσ₁_gt1 : 1 < σ₁ := by dsimp [σ₁]; linarith [div_pos zero_lt_one hL_pos]
  set X : ℕ := ⌊U⌋₊
  have hX_ge1 : 1 ≤ X := Nat.le_floor (by exact_mod_cast hU_ge1)
  have hX_le_U : (X : ℝ) ≤ U := Nat.floor_le hU_pos.le
  have hU_lt_X1 : U < ((X + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one U
  set A : ℝ := U - L
  set B : ℝ := 2 * U + L
  have hL_le_halfU : L ≤ U / 2 := by
    have h1 : 1 + L / 2 ≤ Real.exp (L / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (L / 2)
    have h2 : (1 + L / 2) ^ 2 ≤ U := by
      have hsq : (Real.exp (L / 2)) ^ 2 = U := by
        rw [sq, ← Real.exp_add, show L / 2 + L / 2 = L by ring, Real.exp_log hU_pos]
      rw [← hsq]
      exact pow_le_pow_left₀ (by positivity) h1 2
    nlinarith only [h2, hL_ge20]
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hlen_le : B - A ≤ 2 * U := by dsimp [A, B]; linarith
  -- 1. Uniform finite Dirichlet approximation M ≥ X on Re(w) = σ₁
  have hsum_σ₁ : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ σ₁) := by
    have h1 : Summable (fun m : ℕ => 1 / (m : ℝ) ^ σ₁) :=
      Real.summable_one_div_nat_rpow.mpr hσ₁_gt1
    exact ((summable_nat_add_iff 1).mpr h1).congr fun m => by push_cast; rfl
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ,
      (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ σ₁) -
        (∑ m ∈ Finset.range M₀, 1 / ((m : ℝ) + 1) ^ σ₁) < 1 / U ^ 2 := by
    have htend := hsum_σ₁.hasSum.tendsto_sum_nat
    have hev := (tendsto_order.mp htend).1 ((∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ σ₁) - 1 / U ^ 2)
      (sub_lt_self _ (by positivity))
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
    exact ⟨M₀, by linarith [hM₀ M₀ le_rfl]⟩
  let M : ℕ := max X M₀
  have hXM : X ≤ M := le_max_left X M₀
  have hM₀M : M₀ ≤ M := le_max_right X M₀
  have htail_M : (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ σ₁) -
      (∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1) ^ σ₁) ≤ 1 / U ^ 2 := by
    have hmono : (∑ m ∈ Finset.range M₀, 1 / ((m : ℝ) + 1) ^ σ₁) ≤
        ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1) ^ σ₁ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM₀M) fun _ _ _ => by positivity
    linarith
  have hzeta_approx : ∀ u : ℝ,
      ‖riemannZeta ((σ₁ : ℂ) + (u : ℂ) * I) -
        ∑ m ∈ Finset.Icc 1 M, (m : ℂ) ^ (-((σ₁ : ℂ) + (u : ℂ) * I))‖ ≤ 1 / U ^ 2 := by
    intro u
    let w : ℂ := (σ₁ : ℂ) + (u : ℂ) * I
    have hw_re : w.re = σ₁ := by simp [w]
    have hw_gt1 : 1 < w.re := by rw [hw_re]; exact hσ₁_gt1
    have hrange_eq : (∑ m ∈ Finset.Icc 1 M, (m : ℂ) ^ (-w)) =
        ∑ k ∈ Finset.range M, (1 : ℂ) / ((k : ℂ) + 1) ^ w := by
      induction M with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), Finset.sum_range_succ, ih]
        congr 1
        push_cast
        rw [Complex.cpow_neg, one_div]
    change ‖riemannZeta w - ∑ m ∈ Finset.Icc 1 M, (m : ℂ) ^ (-w)‖ ≤ 1 / U ^ 2
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw_gt1, hrange_eq]
    have hnorm_term : ∀ k : ℕ, ‖(1 : ℂ) / ((k : ℂ) + 1) ^ w‖ = 1 / ((k : ℝ) + 1) ^ σ₁ := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hcast : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [norm_div, norm_one, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, hw_re]
    have hsum_w : Summable (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1) ^ w) :=
      Summable.of_norm (by simp_rw [hnorm_term]; exact hsum_σ₁)
    have htail_eq_c :
        (∑' k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ^ w) -
          (∑ k ∈ Finset.range M, (1 : ℂ) / ((k : ℂ) + 1) ^ w) =
        ∑' k : ℕ, (1 : ℂ) / (((k + M : ℕ) : ℂ) + 1) ^ w := by
      have h1 := hsum_w.sum_add_tsum_nat_add M
      have hcongr : (∑' k : ℕ, (1 : ℂ) / (((k + M : ℕ) : ℂ) + 1) ^ w) =
          ∑' k : ℕ, (fun m : ℕ => (1 : ℂ) / ((m : ℂ) + 1) ^ w) (k + M) :=
        tsum_congr fun k => by push_cast; rfl
      rw [hcongr, ← h1, add_sub_cancel_left]
    have htail_eq_r :
        (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ σ₁) -
          (∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 1) ^ σ₁) =
        ∑' k : ℕ, 1 / (((k + M : ℕ) : ℝ) + 1) ^ σ₁ := by
      have h1 := hsum_σ₁.sum_add_tsum_nat_add M
      have hcongr : (∑' k : ℕ, 1 / (((k + M : ℕ) : ℝ) + 1) ^ σ₁) =
          ∑' k : ℕ, (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ σ₁) (k + M) :=
        tsum_congr fun k => by push_cast; rfl
      rw [hcongr, ← h1, add_sub_cancel_left]
    have hsum_shift : Summable (fun k : ℕ => ‖(1 : ℂ) / (((k + M : ℕ) : ℂ) + 1) ^ w‖) := by
      have hs := (summable_nat_add_iff M).mpr hsum_σ₁
      refine hs.congr fun k => ?_
      simpa [Nat.cast_add] using (hnorm_term (k + M)).symm
    rw [htail_eq_c]
    calc ‖∑' k : ℕ, (1 : ℂ) / (((k + M : ℕ) : ℂ) + 1) ^ w‖
        ≤ ∑' k : ℕ, ‖(1 : ℂ) / (((k + M : ℕ) : ℂ) + 1) ^ w‖ := norm_tsum_le_tsum_norm hsum_shift
      _ = ∑' k : ℕ, 1 / (((k + M : ℕ) : ℝ) + 1) ^ σ₁ :=
          tsum_congr fun k => by simpa [Nat.cast_add] using hnorm_term (k + M)
      _ = (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ σ₁) -
            (∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 1) ^ σ₁) := htail_eq_r.symm
      _ ≤ 1 / U ^ 2 := htail_M
  have hmoeb_le : ∀ u : ℝ, ‖moebiusPoly X ((σ₁ : ℂ) + (u : ℂ) * I)‖ ≤ U := by
    intro u
    unfold moebiusPoly
    calc ‖∑ k ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
            (k : ℂ) ^ (-((σ₁ : ℂ) + (u : ℂ) * I))‖
        ≤ ∑ k ∈ Finset.Icc 1 X,
            ‖((ArithmeticFunction.moebius k : ℤ) : ℂ) *
              (k : ℂ) ^ (-((σ₁ : ℂ) + (u : ℂ) * I))‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 X, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
          have hmu : ‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ ≤ 1 := by
            rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hpow1 : (k : ℝ) ^ (-((σ₁ : ℂ) + (u : ℂ) * I)).re ≤ 1 := by
            have hre : (-((σ₁ : ℂ) + (u : ℂ) * I)).re = -σ₁ := by simp
            rw [hre]
            exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk1) (by linarith)
          exact (mul_le_mul hmu hpow1 (Real.rpow_nonneg hk_pos.le _) zero_le_one).trans (by norm_num)
      _ = (X : ℝ) := by simp
      _ ≤ U := hX_le_U
  -- 2. Finite Dirichlet polynomial Q(u) = Z_M(σ₁ + u*I) * M_X(σ₁ + u*I) - 1
  let K : ℕ := M * X
  let c : ℕ → ℂ := fun n => ((mollifierCoeff M X n : ℤ) : ℂ) * (((n : ℝ) ^ (-σ₁) : ℝ) : ℂ)
  let Q : ℝ → ℂ := fun u => ∑ n ∈ Finset.Icc (X + 1) K, c n * (n : ℂ) ^ (-((u : ℂ) * I))
  have hQ_eq : ∀ u : ℝ,
      (∑ m ∈ Finset.Icc 1 M, (m : ℂ) ^ (-((σ₁ : ℂ) + (u : ℂ) * I))) *
          moebiusPoly X ((σ₁ : ℂ) + (u : ℂ) * I) - 1 = Q u := by
    intro u
    rw [partialZeta_mul_moebiusPoly_sub_one hX_ge1 hXM ((σ₁ : ℂ) + (u : ℂ) * I)]
    dsimp [Q, K, c]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : -((σ₁ : ℂ) + (u : ℂ) * I) = ((-σ₁ : ℝ) : ℂ) + (-((u : ℂ) * I)) := by
      push_cast; ring
    rw [hadd, Complex.cpow_add _ _ hn0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow hn_pos.le, mul_assoc]
  have hcn_le : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ₁) := by
    intro n _
    dsimp [c]
    rw [norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact mul_le_mul_of_nonneg_right (abs_mollifierCoeff_le_divisors_card M X n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- 3. Bound ∫ u in A..B, ‖Q u‖ ^ 2 ≤ 2000 * L ^ 8 via integral_norm_sq_dirichletPoly_le
  have hint_Q_bound : (∫ u : ℝ in A..B, ‖Q u‖ ^ 2) ≤ 2000 * L ^ 8 := by
    have hbase := integral_norm_sq_dirichletPoly_le (N₁ := X + 1) (N₂ := K) (by omega) c hAB
    have h2plusL : (2 + L) ^ 4 ≤ 16 * L ^ 4 := by
      have hle : 2 + L ≤ 2 * L := by linarith
      calc (2 + L) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by positivity) hle 4
        _ = 16 * L ^ 4 := by ring
    have hdiv_sum_σ₁ :
        (∑ n ∈ Finset.Icc 1 K, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-σ₁)) ≤ 16 * L ^ 4 := by
      have h1 := sum_Icc_divisors_card_sq_rpow_le K hσ₁_gt1
      have hsub_σ₁ : 2 + 1 / (σ₁ - 1) = 2 + L := by
        dsimp [σ₁]
        field_simp [hL_pos.ne']
        ring
      rw [hsub_σ₁] at h1
      exact h1.trans h2plusL
    have hσ₂_gt1 : 1 < 1 + 2 / L := by linarith [div_pos zero_lt_two hL_pos]
    have hdiv_sum_σ₂ :
        (∑ n ∈ Finset.Icc 1 K, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 / L))) ≤ L ^ 4 := by
      have h1 := sum_Icc_divisors_card_sq_rpow_le K hσ₂_gt1
      have hsub_σ₂ : 2 + 1 / ((1 + 2 / L) - 1) = 2 + L / 2 := by
        field_simp [hL_pos.ne']
        ring
      rw [hsub_σ₂] at h1
      have hleL : (2 + L / 2) ^ 4 ≤ L ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      exact h1.trans hleL
    have hsub_XK : Finset.Icc (X + 1) K ⊆ Finset.Icc 1 K :=
      Finset.Icc_subset_Icc_left (by omega)
    -- 3a. Diagonal bound ≤ 2 * L ^ 4
    have hdiag : (B - A) * (∑ n ∈ Finset.Icc (X + 1) K, ‖c n‖ ^ 2) ≤ 2 * L ^ 4 := by
      have hsum_sq : (∑ n ∈ Finset.Icc (X + 1) K, ‖c n‖ ^ 2) ≤ (1 / U) * L ^ 4 := by
        calc (∑ n ∈ Finset.Icc (X + 1) K, ‖c n‖ ^ 2)
            ≤ ∑ n ∈ Finset.Icc (X + 1) K,
                (1 / U) * ((n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 / L))) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hnX1 : X + 1 ≤ n := (Finset.mem_Icc.mp hn).1
              have hn_gt_U : U < (n : ℝ) := lt_of_lt_of_le hU_lt_X1 (by exact_mod_cast hnX1)
              have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hU_pos hn_gt_U
              have hc_sq : ‖c n‖ ^ 2 ≤
                  (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-2 * σ₁) := by
                have hc1 := hcn_le n (by omega)
                have hsq1 := pow_le_pow_left₀ (norm_nonneg (c n)) hc1 2
                rw [mul_pow, sq ((n : ℝ) ^ (-σ₁)), ← Real.rpow_add hn_pos,
                  show -σ₁ + -σ₁ = -2 * σ₁ by ring] at hsq1
                exact hsq1
              have hexp_split : (n : ℝ) ^ (-2 * σ₁) =
                  (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 + 2 / L)) := by
                rw [← Real.rpow_add hn_pos]
                congr 1
                dsimp [σ₁]
                ring
              have hn_inv : (n : ℝ) ^ (-1 : ℝ) ≤ 1 / U := by
                rw [Real.rpow_neg_one, ← one_div]
                exact one_div_le_one_div_of_le hU_pos hn_gt_U.le
              calc ‖c n‖ ^ 2
                  ≤ (n.divisors.card : ℝ) ^ 2 *
                      ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 + 2 / L))) := by
                    rwa [hexp_split] at hc_sq
                _ ≤ (n.divisors.card : ℝ) ^ 2 * ((1 / U) * (n : ℝ) ^ (-(1 + 2 / L))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hn_inv (Real.rpow_nonneg hn_pos.le _))
                      (sq_nonneg _)
                _ = (1 / U) * ((n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 / L))) := by ring
          _ = (1 / U) * ∑ n ∈ Finset.Icc (X + 1) K,
                (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 / L)) := by
              rw [← Finset.mul_sum]
          _ ≤ (1 / U) * ∑ n ∈ Finset.Icc 1 K,
                (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 / L)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_XK fun _ _ _ => by positivity)
                (by positivity)
          _ ≤ (1 / U) * L ^ 4 := mul_le_mul_of_nonneg_left hdiv_sum_σ₂ (by positivity)
      calc (B - A) * (∑ n ∈ Finset.Icc (X + 1) K, ‖c n‖ ^ 2)
          ≤ (2 * U) * ((1 / U) * L ^ 4) :=
            mul_le_mul hlen_le hsum_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 2 * L ^ 4 := by field_simp [hU_pos.ne']
    -- 3b. Far off-diagonal bound ≤ 1024 * L ^ 8
    have hfar : 4 * (∑ n ∈ Finset.Icc (X + 1) K, ‖c n‖) ^ 2 ≤ 1024 * L ^ 8 := by
      have hsum_c : (∑ n ∈ Finset.Icc (X + 1) K, ‖c n‖) ≤ 16 * L ^ 4 := by
        calc (∑ n ∈ Finset.Icc (X + 1) K, ‖c n‖)
            ≤ ∑ n ∈ Finset.Icc (X + 1) K,
                (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-σ₁) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
              have hd_ge1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
                have hmem1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
                have hpos_card : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, hmem1⟩
                exact_mod_cast hpos_card
              have hd_sq : (n.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) ^ 2 := by
                nlinarith only [hd_ge1]
              exact (hcn_le n hn1).trans
                (mul_le_mul_of_nonneg_right hd_sq (Real.rpow_nonneg (Nat.cast_nonneg n) _))
          _ ≤ ∑ n ∈ Finset.Icc 1 K, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-σ₁) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_XK fun _ _ _ => by positivity
          _ ≤ 16 * L ^ 4 := hdiv_sum_σ₁
      have hsq_c : (∑ n ∈ Finset.Icc (X + 1) K, ‖c n‖) ^ 2 ≤ (16 * L ^ 4) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum_c 2
      linarith [show 4 * (16 * L ^ 4) ^ 2 = 1024 * L ^ 8 by ring]
    -- 3c. Near off-diagonal bound ≤ 512 * L ^ 5
    have hnear : 8 * (∑ m ∈ Finset.Icc (X + 1) K,
        ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
          ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ)))) ≤ 512 * L ^ 5 := by
      let dm : ℕ → ℝ := fun k => (k.divisors.card : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 / L))
      have hterm_split : ∀ m ∈ Finset.Icc (X + 1) K,
          ∀ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
            ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ))) ≤
              dm m * ((1 : ℝ) / (((n - m : ℕ) : ℝ))) +
                2 * dm n * ((1 : ℝ) / (((n - m : ℕ) : ℝ))) := by
        intro m hm n hn
        have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hmn1 : m + 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn2m : n ≤ 2 * m := le_trans (Finset.mem_Icc.mp hn).2 (min_le_right _ _)
        have hn1 : 1 ≤ n := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hcast_sub : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        have hsub_pos : 0 < (n : ℝ) - (m : ℝ) := by
          rw [← hcast_sub]
          exact_mod_cast (show 0 < n - m by omega)
        have hcm := hcn_le m hm1
        have hcn := hcn_le n hn1
        have hprod_c : ‖c m‖ * ‖c n‖ ≤
            ((m.divisors.card : ℝ) ^ 2 + (n.divisors.card : ℝ) ^ 2) *
              ((m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁)) := by
          have h1 : ‖c m‖ * ‖c n‖ ≤
              ((m.divisors.card : ℝ) * (n.divisors.card : ℝ)) *
                ((m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁)) := by
            calc ‖c m‖ * ‖c n‖
                ≤ ((m.divisors.card : ℝ) * (m : ℝ) ^ (-σ₁)) *
                    ((n.divisors.card : ℝ) * (n : ℝ) ^ (-σ₁)) :=
                  mul_le_mul hcm hcn (norm_nonneg _) (by positivity)
              _ = ((m.divisors.card : ℝ) * (n.divisors.card : ℝ)) *
                    ((m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁)) := by ring
          have hamgm : (m.divisors.card : ℝ) * (n.divisors.card : ℝ) ≤
              (m.divisors.card : ℝ) ^ 2 + (n.divisors.card : ℝ) ^ 2 := by
            nlinarith only [sq_nonneg ((m.divisors.card : ℝ) - (n.divisors.card : ℝ))]
          exact h1.trans (mul_le_mul_of_nonneg_right hamgm (by positivity))
        have hm_pow : (m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁) * (m : ℝ) ≤
            (m : ℝ) ^ (-(1 + 2 / L)) := by
          have hle_nm : (n : ℝ) ^ (-σ₁) ≤ (m : ℝ) ^ (-σ₁) :=
            Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast (show m ≤ n by omega)) (by linarith)
          calc (m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁) * (m : ℝ)
              ≤ (m : ℝ) ^ (-σ₁) * (m : ℝ) ^ (-σ₁) * (m : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
                gcongr
            _ = (m : ℝ) ^ (-σ₁ + -σ₁ + 1) := by
                rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
            _ = (m : ℝ) ^ (-(1 + 2 / L)) := by
                congr 1; dsimp [σ₁]; ring
        have hn_pow : (m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁) * (m : ℝ) ≤
            2 * (n : ℝ) ^ (-(1 + 2 / L)) := by
          have hm1_eq : (m : ℝ) ^ (-σ₁) * (m : ℝ) = (m : ℝ) ^ (-(1 / L)) := by
            calc (m : ℝ) ^ (-σ₁) * (m : ℝ)
                = (m : ℝ) ^ (-σ₁) * (m : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (m : ℝ) ^ (-σ₁ + 1) := by rw [← Real.rpow_add hm_pos]
              _ = (m : ℝ) ^ (-(1 / L)) := by congr 1; dsimp [σ₁]; ring
          have hn2_le : (n : ℝ) / 2 ≤ (m : ℝ) := by
            have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn2m
            linarith
          have h2_pow : (2 : ℝ) ^ (1 / L) ≤ 2 := by
            calc (2 : ℝ) ^ (1 / L) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    ((div_le_one hL_pos).mpr (by linarith))
              _ = 2 := Real.rpow_one 2
          have hm_invL : (m : ℝ) ^ (-(1 / L)) ≤ 2 * (n : ℝ) ^ (-(1 / L)) := by
            calc (m : ℝ) ^ (-(1 / L))
                ≤ ((n : ℝ) / 2) ^ (-(1 / L)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hn2_le
                    (neg_nonpos.mpr (by positivity))
              _ = (n : ℝ) ^ (-(1 / L)) / (2 : ℝ) ^ (-(1 / L)) :=
                  Real.div_rpow hn_pos.le zero_le_two _
              _ = (2 : ℝ) ^ (1 / L) * (n : ℝ) ^ (-(1 / L)) := by
                  rw [Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
              _ ≤ 2 * (n : ℝ) ^ (-(1 / L)) :=
                  mul_le_mul_of_nonneg_right h2_pow (Real.rpow_nonneg hn_pos.le _)
          calc (m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁) * (m : ℝ)
              = ((m : ℝ) ^ (-σ₁) * (m : ℝ)) * (n : ℝ) ^ (-σ₁) := by ring
            _ = (m : ℝ) ^ (-(1 / L)) * (n : ℝ) ^ (-σ₁) := by rw [hm1_eq]
            _ ≤ (2 * (n : ℝ) ^ (-(1 / L))) * (n : ℝ) ^ (-σ₁) :=
                mul_le_mul_of_nonneg_right hm_invL (Real.rpow_nonneg hn_pos.le _)
            _ = 2 * ((n : ℝ) ^ (-(1 / L)) * (n : ℝ) ^ (-σ₁)) := by ring
            _ = 2 * (n : ℝ) ^ (-(1 + 2 / L)) := by
                rw [← Real.rpow_add hn_pos]
                congr 2; dsimp [σ₁]; ring
        rw [hcast_sub]
        have hstep1 := mul_le_mul_of_nonneg_right hprod_c (div_nonneg hm_pos.le hsub_pos.le)
        have hrew1 : (((m.divisors.card : ℝ) ^ 2 + (n.divisors.card : ℝ) ^ 2) *
            ((m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁))) * ((m : ℝ) / ((n : ℝ) - (m : ℝ))) =
            (m.divisors.card : ℝ) ^ 2 * ((m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁) * (m : ℝ)) *
              (1 / ((n : ℝ) - (m : ℝ))) +
            (n.divisors.card : ℝ) ^ 2 * ((m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁) * (m : ℝ)) *
              (1 / ((n : ℝ) - (m : ℝ))) := by ring
        rw [hrew1] at hstep1
        have ha1 : (m.divisors.card : ℝ) ^ 2 * ((m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁) * (m : ℝ)) *
            (1 / ((n : ℝ) - (m : ℝ))) ≤ dm m * (1 / ((n : ℝ) - (m : ℝ))) := by
          dsimp [dm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm_pow (sq_nonneg _)) (by positivity)
        have ha2 : (n.divisors.card : ℝ) ^ 2 * ((m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁) * (m : ℝ)) *
            (1 / ((n : ℝ) - (m : ℝ))) ≤ 2 * dm n * (1 / ((n : ℝ) - (m : ℝ))) := by
          have h2 : (n.divisors.card : ℝ) ^ 2 * ((m : ℝ) ^ (-σ₁) * (n : ℝ) ^ (-σ₁) * (m : ℝ)) ≤
              2 * dm n := by
            dsimp [dm]
            have := mul_le_mul_of_nonneg_left hn_pow (sq_nonneg (n.divisors.card : ℝ))
            linarith
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        linarith only [hstep1, ha1, ha2]
      have hdm_log_sum :
          (∑ k ∈ Finset.Icc 1 K, dm k * (1 + Real.log (k : ℝ))) ≤ 16 * L ^ 5 := by
        calc (∑ k ∈ Finset.Icc 1 K, dm k * (1 + Real.log (k : ℝ)))
            ≤ ∑ k ∈ Finset.Icc 1 K,
                L * ((k.divisors.card : ℝ) ^ 2 * (k : ℝ) ^ (-σ₁)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
              have hexp : (k : ℝ) ^ (-(1 + 2 / L)) = (k : ℝ) ^ (-σ₁) * (k : ℝ) ^ (-(1 / L)) := by
                rw [← Real.rpow_add hk_pos]
                congr 1; dsimp [σ₁]; ring
              have hlogL := one_add_log_mul_rpow_neg_inv_le k hk1 (L := L) (by linarith only [hL_ge20])
              dsimp [dm]
              rw [hexp]
              calc (k.divisors.card : ℝ) ^ 2 * ((k : ℝ) ^ (-σ₁) * (k : ℝ) ^ (-(1 / L))) *
                    (1 + Real.log (k : ℝ))
                  = ((k.divisors.card : ℝ) ^ 2 * (k : ℝ) ^ (-σ₁)) *
                      ((1 + Real.log (k : ℝ)) * (k : ℝ) ^ (-(1 / L))) := by ring
                _ ≤ ((k.divisors.card : ℝ) ^ 2 * (k : ℝ) ^ (-σ₁)) * L :=
                    mul_le_mul_of_nonneg_left hlogL (by positivity)
                _ = L * ((k.divisors.card : ℝ) ^ 2 * (k : ℝ) ^ (-σ₁)) := by ring
          _ = L * ∑ k ∈ Finset.Icc 1 K, (k.divisors.card : ℝ) ^ 2 * (k : ℝ) ^ (-σ₁) := by
              rw [← Finset.mul_sum]
          _ ≤ L * (16 * L ^ 4) := mul_le_mul_of_nonneg_left hdiv_sum_σ₁ hL_pos.le
          _ = 16 * L ^ 5 := by ring
      have hpart1 :
          (∑ m ∈ Finset.Icc (X + 1) K,
            ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
              dm m * ((1 : ℝ) / (((n - m : ℕ) : ℝ)))) ≤ 16 * L ^ 5 := by
        have hstep_m : ∀ m ∈ Finset.Icc (X + 1) K,
            (∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
              dm m * ((1 : ℝ) / (((n - m : ℕ) : ℝ)))) ≤ dm m * (1 + Real.log (m : ℝ)) := by
          intro m hm
          have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp [dm]; positivity)
          have hsub_m : Finset.Icc (m + 1) (min K (2 * m)) ⊆ Finset.Icc (m + 1) (m + m) := by
            intro n hn
            rw [Finset.mem_Icc] at hn ⊢
            have : n ≤ 2 * m := le_trans hn.2 (min_le_right _ _)
            omega
          calc (∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)), (1 : ℝ) / (((n - m : ℕ) : ℝ)))
              ≤ ∑ n ∈ Finset.Icc (m + 1) (m + m), (1 : ℝ) / (((n - m : ℕ) : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun _ _ _ => by positivity
            _ = ∑ h ∈ Finset.Icc 1 m, (1 : ℝ) / (h : ℝ) := sum_Icc_shifted_inv_le m m
            _ ≤ 1 + Real.log (max 1 (m : ℝ)) := sum_Icc_inv_le_one_add_log m
            _ = 1 + Real.log (m : ℝ) := by rw [max_eq_right (by exact_mod_cast hm1)]
        calc (∑ m ∈ Finset.Icc (X + 1) K,
              ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
                dm m * ((1 : ℝ) / (((n - m : ℕ) : ℝ))))
            ≤ ∑ m ∈ Finset.Icc (X + 1) K, dm m * (1 + Real.log (m : ℝ)) :=
              Finset.sum_le_sum hstep_m
          _ ≤ ∑ m ∈ Finset.Icc 1 K, dm m * (1 + Real.log (m : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_XK fun m hm _ => by
                have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
                have hlog_nn := Real.log_nonneg hm1
                dsimp [dm]; positivity
          _ ≤ 16 * L ^ 5 := hdm_log_sum
      have hpart2 :
          (∑ m ∈ Finset.Icc (X + 1) K,
            ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
              2 * dm n * ((1 : ℝ) / (((n - m : ℕ) : ℝ)))) ≤ 32 * L ^ 5 := by
        have hrect_le :
            (∑ m ∈ Finset.Icc (X + 1) K,
              ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
                2 * dm n * ((1 : ℝ) / (((n - m : ℕ) : ℝ)))) ≤
            ∑ m ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 K,
              (if m < n then 2 * dm n * ((1 : ℝ) / (((n - m : ℕ) : ℝ))) else 0) := by
          calc (∑ m ∈ Finset.Icc (X + 1) K,
                ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
                  2 * dm n * ((1 : ℝ) / (((n - m : ℕ) : ℝ))))
              ≤ ∑ m ∈ Finset.Icc 1 K,
                  ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
                    2 * dm n * ((1 : ℝ) / (((n - m : ℕ) : ℝ))) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_XK fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => by dsimp [dm]; positivity
            _ ≤ ∑ m ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 K,
                  (if m < n then 2 * dm n * ((1 : ℝ) / (((n - m : ℕ) : ℝ))) else 0) := by
                refine Finset.sum_le_sum fun m _ => ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by
                  dsimp [dm]; positivity
                intro n hn
                rw [Finset.mem_Icc] at hn
                rw [Finset.mem_filter, Finset.mem_Icc]
                have : n ≤ K := le_trans hn.2 (min_le_left _ _)
                exact ⟨⟨by omega, this⟩, by omega⟩
        rw [Finset.sum_comm] at hrect_le
        calc (∑ m ∈ Finset.Icc (X + 1) K,
              ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
                2 * dm n * ((1 : ℝ) / (((n - m : ℕ) : ℝ))))
            ≤ ∑ n ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 K,
                (if m < n then 2 * dm n * ((1 : ℝ) / (((n - m : ℕ) : ℝ))) else 0) := hrect_le
          _ ≤ ∑ n ∈ Finset.Icc 1 K, 2 * (dm n * (1 + Real.log (n : ℝ))) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              rw [← Finset.sum_filter]
              have hfilt : (Finset.Icc 1 K).filter (fun m => m < n) = Finset.Icc 1 (n - 1) := by
                ext m
                have hnK : n ≤ K := (Finset.mem_Icc.mp hn).2
                simp only [Finset.mem_filter, Finset.mem_Icc]
                omega
              rw [hfilt, ← Finset.mul_sum]
              have hrev := (sum_Icc_rev_shifted_inv_le n).trans (sum_Icc_inv_le_one_add_log n)
              rw [max_eq_right (by exact_mod_cast hn1)] at hrev
              have hm1 := mul_le_mul_of_nonneg_left hrev (by dsimp [dm]; positivity : 0 ≤ 2 * dm n)
              linarith
          _ = 2 * ∑ n ∈ Finset.Icc 1 K, dm n * (1 + Real.log (n : ℝ)) := by rw [← Finset.mul_sum]
          _ ≤ 2 * (16 * L ^ 5) := mul_le_mul_of_nonneg_left hdm_log_sum zero_le_two
          _ = 32 * L ^ 5 := by ring
      have hcomb :
          (∑ m ∈ Finset.Icc (X + 1) K,
            ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
              ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ)))) ≤ 48 * L ^ 5 := by
        calc (∑ m ∈ Finset.Icc (X + 1) K,
              ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
                ‖c m‖ * ‖c n‖ * ((m : ℝ) / ((n : ℝ) - (m : ℝ))))
            ≤ ∑ m ∈ Finset.Icc (X + 1) K,
                ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
                  (dm m * ((1 : ℝ) / (((n - m : ℕ) : ℝ))) +
                    2 * dm n * ((1 : ℝ) / (((n - m : ℕ) : ℝ)))) :=
              Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm_split m hm n hn
          _ = (∑ m ∈ Finset.Icc (X + 1) K,
                ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
                  dm m * ((1 : ℝ) / (((n - m : ℕ) : ℝ)))) +
              (∑ m ∈ Finset.Icc (X + 1) K,
                ∑ n ∈ Finset.Icc (m + 1) (min K (2 * m)),
                  2 * dm n * ((1 : ℝ) / (((n - m : ℕ) : ℝ)))) := by
              simp only [Finset.sum_add_distrib]
          _ ≤ 16 * L ^ 5 + 32 * L ^ 5 := add_le_add hpart1 hpart2
          _ = 48 * L ^ 5 := by ring
      have hL5_nn : 0 ≤ L ^ 5 := pow_nonneg hL_pos.le 5
      linarith only [hcomb, hL5_nn]
    have hL4_le_L8 : L ^ 4 ≤ L ^ 8 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hL5_le_L8 : L ^ 5 ≤ L ^ 8 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hL8_nn : 0 ≤ L ^ 8 := pow_nonneg hL_pos.le 8
    dsimp only [Q]
    linarith only [hbase, hdiag, hfar, hnear, hL4_le_L8, hL5_le_L8, hL8_nn]
  -- 4. Pass from finite Q(u) to riemannZeta(σ₁ + u*I) * moebiusPoly X (σ₁ + u*I) - 1
  let F : ℝ → ℂ := fun u =>
    riemannZeta ((σ₁ : ℂ) + (u : ℂ) * I) * moebiusPoly X ((σ₁ : ℂ) + (u : ℂ) * I) - 1
  have hcont_F : Continuous (fun u : ℝ => ‖F u‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm (Continuous.sub (Continuous.mul ?_ ?_) continuous_const)) 2
    · refine continuous_iff_continuousAt.mpr fun u => ?_
      have hne1 : ((σ₁ : ℂ) + (u : ℂ) * I) ≠ 1 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hlin : Continuous (fun t : ℝ => (σ₁ : ℂ) + (t : ℂ) * I) := by fun_prop
      exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (σ₁ : ℂ) + (t : ℂ) * I)
        (differentiableAt_riemannZeta hne1).continuousAt hlin.continuousAt
    · exact (differentiable_moebiusPoly X).continuous.comp (by fun_prop)
  have hcont_Q : Continuous (fun u : ℝ => ‖Q u‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm (continuous_sum_finset _ fun n hn => ?_)) 2
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    refine Continuous.mul continuous_const ?_
    have h1 : Continuous (fun u : ℝ => -((u : ℂ) * I) * Complex.log (n : ℂ)) := by fun_prop
    refine h1.cexp.congr fun u => ?_
    rw [Complex.cpow_def_of_ne_zero hn0, mul_comm]
  have hpt : ∀ u ∈ Set.Icc A B, ‖F u‖ ^ 2 ≤ 2 * ‖Q u‖ ^ 2 + 2 / U ^ 2 := by
    intro u _
    have hdiff : F u - Q u =
        (riemannZeta ((σ₁ : ℂ) + (u : ℂ) * I) -
          ∑ m ∈ Finset.Icc 1 M, (m : ℂ) ^ (-((σ₁ : ℂ) + (u : ℂ) * I))) *
        moebiusPoly X ((σ₁ : ℂ) + (u : ℂ) * I) := by
      rw [← hQ_eq u]
      dsimp [F]
      ring
    have herr : ‖F u - Q u‖ ≤ 1 / U := by
      rw [hdiff, norm_mul]
      calc ‖riemannZeta ((σ₁ : ℂ) + (u : ℂ) * I) -
              ∑ m ∈ Finset.Icc 1 M, (m : ℂ) ^ (-((σ₁ : ℂ) + (u : ℂ) * I))‖ *
            ‖moebiusPoly X ((σ₁ : ℂ) + (u : ℂ) * I)‖
          ≤ (1 / U ^ 2) * U :=
            mul_le_mul (hzeta_approx u) (hmoeb_le u) (norm_nonneg _) (by positivity)
        _ = 1 / U := by field_simp [hU_pos.ne']
    have htri : ‖F u‖ ≤ ‖Q u‖ + 1 / U := by
      have h1 := norm_le_norm_sub_add (F u) (Q u)
      linarith only [h1, herr]
    have hsq1 : ‖F u‖ ^ 2 ≤ (‖Q u‖ + 1 / U) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (F u)) htri 2
    have hsq2 : (‖Q u‖ + 1 / U) ^ 2 ≤ 2 * ‖Q u‖ ^ 2 + 2 * (1 / U) ^ 2 := by
      nlinarith only [sq_nonneg (‖Q u‖ - 1 / U)]
    have h2U : 2 * (1 / U) ^ 2 = 2 / U ^ 2 := by ring
    linarith only [hsq1, hsq2, h2U]
  have hint_rhs : IntervalIntegrable (fun u : ℝ => 2 * ‖Q u‖ ^ 2 + 2 / U ^ 2) volume A B :=
    ((hcont_Q.const_mul 2).add continuous_const).intervalIntegrable (μ := volume) A B
  have hmono := intervalIntegral.integral_mono_on hAB
    (hcont_F.intervalIntegrable (μ := volume) A B) hint_rhs hpt
  rw [intervalIntegral.integral_add
      ((hcont_Q.const_mul 2).intervalIntegrable (μ := volume) A B)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hrem_le : (B - A) * (2 / U ^ 2) ≤ 4 := by
    have h4U : (2 * U) * (2 / U ^ 2) = 4 / U := by
      have hU20 : U ^ 2 ≠ 0 := pow_ne_zero 2 hU_pos.ne'
      apply mul_right_cancel₀ hU20
      calc (2 * U) * (2 / U ^ 2) * U ^ 2
          = (2 * U) * ((2 / U ^ 2) * U ^ 2) := by ring
        _ = (2 * U) * 2 := by rw [div_mul_cancel₀ 2 hU20]
        _ = ((4 / U) * U) * U := by rw [div_mul_cancel₀ 4 hU_pos.ne']; ring
        _ = (4 / U) * U ^ 2 := by ring
    calc (B - A) * (2 / U ^ 2)
        ≤ (2 * U) * (2 / U ^ 2) := mul_le_mul_of_nonneg_right hlen_le (by positivity)
      _ = 4 / U := h4U
      _ ≤ 4 := div_le_self (by norm_num) hU_ge1
  have hL8_ge1 : (1 : ℝ) ≤ L ^ 8 := one_le_pow₀ (by linarith)
  change (∫ u : ℝ in A..B, ‖F u‖ ^ 2) ≤ 5000 * L ^ 8
  linarith only [hmono, hint_Q_bound, hrem_le, hL8_ge1]

/-!
## 5. Gaussian Rectangle Proof of Carlson's $L^2$ Zero-Density Theorem (`carlson_zero_density`)
-/

private lemma norm_riemannZeta_le_on_strip_one_half_two {w : ℂ}
    (hlo : 1 / 2 ≤ w.re) (hhi : w.re ≤ 2) (him : 1 ≤ |w.im|) :
    ‖riemannZeta w‖ ≤ 3 * |w.im| + 8 := by
  have hw_pos : 0 < w.re := by linarith
  have hw_ne1 : w ≠ 1 := by
    intro h
    rw [h, one_im, abs_zero] at him
    linarith
  have hEM := norm_riemannZeta_sub_sum_le (N := 1) le_rfl hw_pos hw_ne1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
    Real.one_rpow] at hEM
  have hwm1 : 1 ≤ ‖w - 1‖ := by
    have h1 : |w.im| = |(w - 1).im| := by simp
    linarith [Complex.abs_im_le_norm (w - 1)]
  have hw_norm : ‖w‖ ≤ |w.im| + 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hw_pos] at h1
    linarith
  have hd1 : 1 / ‖w - 1‖ ≤ 1 := (div_le_one (lt_of_lt_of_le zero_lt_one hwm1)).mpr hwm1
  have hd2 : ‖w‖ * 1 / w.re ≤ 2 * (|w.im| + 2) := by
    rw [mul_one, div_le_iff₀ hw_pos]
    have : (1 / 2 : ℝ) * (2 * (|w.im| + 2)) ≤ w.re * (2 * (|w.im| + 2)) :=
      mul_le_mul_of_nonneg_right hlo (by positivity)
    linarith
  calc ‖riemannZeta w‖
      ≤ ‖riemannZeta w - 1‖ + ‖(1 : ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ (1 + 2 * (|w.im| + 2)) + 1 := by rw [norm_one]; linarith
    _ ≤ 3 * |w.im| + 8 := by linarith [abs_nonneg w.im]

private lemma carlson_per_zero_gaussian_rect {σ U : ℝ} (hσ_lo : 5 / 8 ≤ σ)
    (hU : Real.exp 500 ≤ U) {ρ : ℂ} (hρ_zero : ρ ∈ riemannZetaZeros)
    (hρ_σ : σ ≤ ρ.re) (hρ_U1 : U ≤ ρ.im) (hρ_U2 : ρ.im ≤ 2 * U) :
    (7 / 32 : ℝ) ≤
      9216 * Real.log U * U ^ (3 - 4 * σ) *
        (∫ u : ℝ in (ρ.im - Real.log U)..(ρ.im + Real.log U),
          ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2) +
      1458 * (Real.log U) ^ 3 * U ^ (4 * (1 - σ)) *
        (∫ u : ℝ in (ρ.im - Real.log U)..(ρ.im + Real.log U),
          ‖riemannZeta (((1 + 1 / Real.log U : ℝ) : ℂ) + (u : ℂ) * I) *
            moebiusPoly ⌊U⌋₊ (((1 + 1 / Real.log U : ℝ) : ℂ) + (u : ℂ) * I) - 1‖ ^ 2) := by
  set L : ℝ := Real.log U
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.exp_pos 500) hU
  have hL_ge500 : 500 ≤ L := by
    have hl := Real.log_le_log (Real.exp_pos 500) hU
    rwa [Real.log_exp] at hl
  have hL_pos : 0 < L := by linarith
  have hU_exp20 : Real.exp 20 ≤ U :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) hU
  have hU_ge1 : 1 ≤ U := le_trans (Real.one_le_exp (by norm_num)) hU_exp20
  have hL_le_halfU : L ≤ U / 2 := by
    have h1 : 1 + L / 2 ≤ Real.exp (L / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (L / 2)
    have h2 : (1 + L / 2) ^ 2 ≤ U := by
      have hsq : (Real.exp (L / 2)) ^ 2 = U := by
        rw [sq, ← Real.exp_add, show L / 2 + L / 2 = L by ring, Real.exp_log hU_pos]
      rw [← hsq]
      exact pow_le_pow_left₀ (by positivity) h1 2
    nlinarith only [h2, hL_ge500]
  set X : ℕ := ⌊U⌋₊
  set Y : ℝ := U ^ 2
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hX_le_U : (X : ℝ) ≤ U := Nat.floor_le hU_pos.le
  set σ₁ : ℝ := 1 + 1 / L
  let FL : ℝ → ℝ := fun u => ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2
  let FR : ℝ → ℝ := fun u =>
    ‖riemannZeta ((σ₁ : ℂ) + (u : ℂ) * I) * moebiusPoly X ((σ₁ : ℂ) + (u : ℂ) * I) - 1‖ ^ 2
  set β : ℝ := ρ.re
  set γ : ℝ := ρ.im
  have hβ_lt1 : β < 1 := by
    by_contra hge1
    push Not at hge1
    exact riemannZeta_ne_zero_of_one_le_re hge1 hρ_zero
  have hρ_eq : ρ = (β : ℂ) + (γ : ℂ) * I := by
    apply Complex.ext <;> simp [β, γ]
  let a : ℝ := 1 / 2 - β
  let b : ℝ := σ₁ - β
  have ha_le : a ≤ -(1 / 8 : ℝ) := by dsimp [a]; linarith
  have ha_gt : -(1 / 2 : ℝ) < a := by dsimp [a]; linarith
  have ha_neg : a < 0 := by linarith
  have hb_ge : 1 / L < b := by dsimp [b, σ₁]; linarith
  have hb_pos : 0 < b := lt_trans (div_pos zero_lt_one hL_pos) hb_ge
  have hb_le_half : b ≤ 1 / 2 := by
    have h1L : 1 / L ≤ 1 / 500 := one_div_le_one_div_of_le (by norm_num) hL_ge500
    dsimp [b, σ₁]
    linarith
  have hbL : b ≤ L := by linarith
  have hab : a ≤ b := le_of_lt (lt_trans ha_neg hb_pos)
  have hba_le1 : b - a ≤ 1 := by
    have h1L : 1 / L ≤ 1 / 500 := one_div_le_one_div_of_le (by norm_num) hL_ge500
    dsimp [a, b, σ₁]
    linarith
  let g : ℂ → ℂ := fun z =>
    (riemannZeta (ρ + z) * moebiusPoly X (ρ + z) - 1) *
      Complex.exp (z ^ 2) * (Y : ℂ) ^ z
  have hg0 : ‖g 0‖ = 1 := by
    dsimp [g]
    have hz0 : riemannZeta ρ = 0 := hρ_zero
    rw [add_zero, hz0, zero_mul, zero_sub, zero_pow (by norm_num : 2 ≠ 0),
      Complex.exp_zero, Complex.cpow_zero, mul_one, mul_one, norm_neg, norm_one]
  let V : Set ℂ := {z : ℂ | 1 < (ρ + z).im}
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_const.add continuous_id))
  have hrect_V : Icc a b ×ℂ Icc (-L) L ⊆ V := by
    intro z ⟨_, hzim⟩
    change 1 < (ρ + z).im
    rw [add_im]
    have h1 : U - L ≤ γ + z.im := by linarith [hzim.1]
    linarith
  have hg_diff : DifferentiableOn ℂ g V := by
    intro z hz
    have hne1 : ρ + z ≠ 1 := by
      intro h1
      have him1 : (ρ + z).im = 0 := by rw [h1, one_im]
      change 1 < (ρ + z).im at hz
      linarith
    have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
    have hd_shift : DifferentiableAt ℂ (fun w : ℂ => ρ + w) z :=
      differentiableAt_id.const_add ρ
    have hd_zeta : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (ρ + w)) z :=
      (differentiableAt_riemannZeta hne1).comp z hd_shift
    have hd_moeb : DifferentiableAt ℂ (fun w : ℂ => moebiusPoly X (ρ + w)) z :=
      (differentiable_moebiusPoly X (ρ + z)).comp z hd_shift
    have hd_exp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w ^ 2)) z :=
      (differentiableAt_id.pow 2).cexp
    have hd_pow : DifferentiableAt ℂ (fun w : ℂ => (Y : ℂ) ^ w) z :=
      differentiableAt_id.const_cpow (Or.inl hY0)
    exact (((hd_zeta.mul hd_moeb).sub (differentiableAt_const 1)).mul hd_exp |>.mul hd_pow).differentiableWithinAt
  have hcauchy : 1 ≤ ‖rectBoundaryIntegral (fun z => g z / z) a b L‖ := by
    rw [← hg0]
    exact norm_zero_le_rectBoundaryIntegral_div ha_neg hb_pos hbL hV_open hrect_V hg_diff
  -- Bound horizontal sides: z = x ± L * I for x ∈ [a, b]
  have hhoriz_pt : ∀ (s : ℝ), |s| = L → ∀ x ∈ Set.Icc a b,
      ‖g ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I)‖ ≤ 1 / 8 := by
    intro s hs_abs x hx
    let z : ℂ := (x : ℂ) + (s : ℂ) * I
    have hz_re : z.re = x := by simp [z]
    have hz_im : z.im = s := by simp [z]
    have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_sq : x ^ 2 ≤ 1 := by
      have hxb := abs_le.mp hx_abs
      nlinarith only [hxb.1, hxb.2]
    have hz_norm : 1 ≤ ‖z‖ := by
      calc (1 : ℝ) ≤ L := by linarith
        _ = |z.im| := by rw [hz_im, hs_abs]
        _ ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hexp_z : ‖Complex.exp (z ^ 2)‖ ≤ Real.exp (1 - L ^ 2) := by
      rw [Complex.norm_exp]
      have hre2 : (z ^ 2).re = x ^ 2 - L ^ 2 := by
        have hs2 : s ^ 2 = L ^ 2 := by rw [← sq_abs s, hs_abs]
        rw [sq, mul_re, hz_re, hz_im, ← sq, ← sq, hs2]
      rw [hre2]
      exact Real.exp_le_exp.mpr (by linarith only [hx_sq])
    have hY_z : ‖(Y : ℂ) ^ z‖ ≤ Real.exp L := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, hz_re]
      dsimp [Y]
      rw [← Real.rpow_natCast U 2, ← Real.rpow_mul hU_pos.le,
        show ((2 : ℕ) : ℝ) * x = 2 * x by push_cast; rfl]
      calc U ^ (2 * x) ≤ U ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hU_ge1 (by linarith [abs_le.mp hx_abs])
        _ = Real.exp L := by rw [Real.rpow_one, Real.exp_log hU_pos]
    have hw_re_lo : 1 / 2 ≤ (ρ + z).re := by
      rw [add_re, hz_re]
      dsimp [a] at hx
      linarith [hx.1]
    have hw_re_hi : (ρ + z).re ≤ 2 := by
      rw [add_re, hz_re]
      have h1L : 1 / L ≤ 1 / 500 := one_div_le_one_div_of_le (by norm_num) hL_ge500
      dsimp [b, σ₁] at hx
      linarith [hx.2]
    have hw_im_lo : 1 ≤ |(ρ + z).im| := by
      rw [add_im, hz_im]
      have hs_le : -L ≤ s := (abs_le.mp (le_of_eq hs_abs)).1
      have hpos_im : 1 ≤ γ + s := by linarith
      exact le_trans hpos_im (le_abs_self _)
    have hw_im_hi : |(ρ + z).im| ≤ 3 * U := by
      rw [add_im, hz_im]
      have hs_le : s ≤ L := (abs_le.mp (le_of_eq hs_abs)).2
      have hs_ge : -L ≤ s := (abs_le.mp (le_of_eq hs_abs)).1
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hzeta_w : ‖riemannZeta (ρ + z)‖ ≤ 10 * U := by
      have h1 := norm_riemannZeta_le_on_strip_one_half_two hw_re_lo hw_re_hi hw_im_lo
      linarith
    have hmoeb_w : ‖moebiusPoly X (ρ + z)‖ ≤ U := by
      unfold moebiusPoly
      calc ‖∑ k ∈ Finset.Icc 1 X,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * (k : ℂ) ^ (-(ρ + z))‖
          ≤ ∑ k ∈ Finset.Icc 1 X,
              ‖((ArithmeticFunction.moebius k : ℤ) : ℂ) * (k : ℂ) ^ (-(ρ + z))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 X, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
            rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
            have hmu : ‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ ≤ 1 := by
              rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one
            have hp1 : (k : ℝ) ^ (-(ρ + z)).re ≤ 1 := by
              rw [neg_re]
              exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk1) (by linarith)
            exact (mul_le_mul hmu hp1 (Real.rpow_nonneg hk_pos.le _) zero_le_one).trans (by norm_num)
        _ = (X : ℝ) := by simp
        _ ≤ U := hX_le_U
    have hzm1 : ‖riemannZeta (ρ + z) * moebiusPoly X (ρ + z) - 1‖ ≤ 11 * Real.exp (2 * L) := by
      have hU2 : U ^ 2 = Real.exp (2 * L) := by
        have heL : U = Real.exp L := (Real.exp_log hU_pos).symm
        rw [heL, sq, ← Real.exp_add, show L + L = 2 * L by ring]
      calc ‖riemannZeta (ρ + z) * moebiusPoly X (ρ + z) - 1‖
          ≤ ‖riemannZeta (ρ + z) * moebiusPoly X (ρ + z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖riemannZeta (ρ + z)‖ * ‖moebiusPoly X (ρ + z)‖ + 1 := by rw [norm_mul, norm_one]
        _ ≤ (10 * U) * U + 1 :=
            add_le_add (mul_le_mul hzeta_w hmoeb_w (norm_nonneg _) (by positivity)) le_rfl
        _ ≤ 11 * U ^ 2 := by nlinarith only [hU_ge1]
        _ = 11 * Real.exp (2 * L) := by rw [hU2]
    have hgz : ‖g z‖ ≤ 11 * Real.exp (1 + 3 * L - L ^ 2) := by
      dsimp [g]
      rw [norm_mul, norm_mul]
      calc ‖riemannZeta (ρ + z) * moebiusPoly X (ρ + z) - 1‖ *
            ‖Complex.exp (z ^ 2)‖ * ‖(Y : ℂ) ^ z‖
          ≤ (11 * Real.exp (2 * L)) * Real.exp (1 - L ^ 2) * Real.exp L :=
            mul_le_mul
              (mul_le_mul hzm1 hexp_z (norm_nonneg _) (by positivity))
              hY_z (norm_nonneg _) (by positivity)
        _ = 11 * (Real.exp (2 * L) * Real.exp (1 - L ^ 2) * Real.exp L) := by ring
        _ = 11 * Real.exp (1 + 3 * L - L ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2; ring
    have hexp_small : 11 * Real.exp (1 + 3 * L - L ^ 2) ≤ 1 / 8 := by
      have hexp_le10 : 1 + 3 * L - L ^ 2 ≤ -10 := by nlinarith only [hL_ge500]
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have h1024 : (1024 : ℝ) ≤ Real.exp 10 := by
        calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ zero_le_two h2_le_e 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      have hinv10 : Real.exp (-10 : ℝ) ≤ 1 / 1024 := by
        rw [Real.exp_neg]
        exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 10)).mpr
          (by linarith [show (1 : ℝ) ≤ (1 / 1024 : ℝ) * 1024 by norm_num,
            mul_le_mul_of_nonneg_left h1024 (by norm_num : (0 : ℝ) ≤ 1 / 1024)])
      calc 11 * Real.exp (1 + 3 * L - L ^ 2)
          ≤ 11 * Real.exp (-10 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le10) (by norm_num)
        _ ≤ 11 * (1 / 1024 : ℝ) := mul_le_mul_of_nonneg_left hinv10 (by norm_num)
        _ ≤ 1 / 8 := by norm_num
    rw [norm_div]
    calc ‖g z‖ / ‖z‖ ≤ ‖g z‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hz_norm
      _ = ‖g z‖ := div_one _
      _ ≤ 1 / 8 := hgz.trans hexp_small
  let I_bot : ℂ := ∫ x : ℝ in a..b, g ((x : ℂ) + ((-L : ℝ) : ℂ) * I) / ((x : ℂ) + ((-L : ℝ) : ℂ) * I)
  let I_top : ℂ := ∫ x : ℝ in a..b, g ((x : ℂ) + (L : ℂ) * I) / ((x : ℂ) + (L : ℂ) * I)
  let I_right : ℂ := ∫ y : ℝ in (-L)..L, g ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)
  let I_left : ℂ := ∫ y : ℝ in (-L)..L, g ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I)
  have hbot_le : ‖I_bot‖ ≤ 1 / 8 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 1 / 8) (f := fun x : ℝ =>
        g ((x : ℂ) + ((-L : ℝ) : ℂ) * I) / ((x : ℂ) + ((-L : ℝ) : ℂ) * I))
      (a := a) (b := b) fun x hx => by
        rw [Set.uIoc_of_le hab] at hx
        exact hhoriz_pt (-L) (by rw [abs_neg, abs_of_pos hL_pos]) x ⟨hx.1.le, hx.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
    change ‖I_bot‖ ≤ (1 / 8 : ℝ) * (b - a) at h1
    nlinarith only [h1, hba_le1]
  have htop_le : ‖I_top‖ ≤ 1 / 8 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 1 / 8) (f := fun x : ℝ =>
        g ((x : ℂ) + (L : ℂ) * I) / ((x : ℂ) + (L : ℂ) * I))
      (a := a) (b := b) fun x hx => by
        rw [Set.uIoc_of_le hab] at hx
        exact hhoriz_pt L (abs_of_pos hL_pos) x ⟨hx.1.le, hx.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
    change ‖I_top‖ ≤ (1 / 8 : ℝ) * (b - a) at h1
    nlinarith only [h1, hba_le1]
  have hsum_vert : (3 / 4 : ℝ) ≤ ‖I_left‖ + ‖I_right‖ := by
    have hrect_def : rectBoundaryIntegral (fun z => g z / z) a b L =
        I_bot - I_top + I * I_right - I * I_left := rfl
    have h1 : ‖rectBoundaryIntegral (fun z => g z / z) a b L‖ ≤
        ‖I_bot - I_top + I * I_right‖ + ‖I_left‖ := by
      rw [hrect_def]
      simpa [norm_mul, Complex.norm_I] using norm_sub_le (I_bot - I_top + I * I_right) (I * I_left)
    have h2 : ‖I_bot - I_top + I * I_right‖ ≤ ‖I_bot - I_top‖ + ‖I_right‖ := by
      simpa [norm_mul, Complex.norm_I] using norm_add_le (I_bot - I_top) (I * I_right)
    have h3 : ‖I_bot - I_top‖ ≤ ‖I_bot‖ + ‖I_top‖ := norm_sub_le I_bot I_top
    linarith only [hcauchy, h1, h2, h3, hbot_le, htop_le]
  have hsq_vert : (9 / 32 : ℝ) ≤ ‖I_left‖ ^ 2 + ‖I_right‖ ^ 2 := by
    nlinarith only [hsum_vert, sq_nonneg (‖I_left‖ - ‖I_right‖)]
  -- 3a. Cauchy-Schwarz on I_left
  have hI_left_sq : ‖I_left‖ ^ 2 ≤
      9216 * L * U ^ (3 - 4 * σ) * (∫ u : ℝ in (γ - L)..(γ + L), FL u) + 1 / 16 := by
    let hL_fun : ℝ → ℝ := fun y => ‖g ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I)‖
    let mL_fun : ℝ → ℝ := fun y =>
      24 * U ^ (1 - 2 * σ) *
        (2 * U ^ (1 / 2 : ℝ) * ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ + 1)
    have hmLL : -L ≤ L := by linarith
    have hg_cont : ContinuousOn g (Icc a b ×ℂ Icc (-L) L) := (hg_diff.mono hrect_V).continuousOn
    have hhL_cont : ContinuousOn hL_fun (Set.Icc (-L) L) := by
      refine ContinuousOn.norm (ContinuousOn.div ?_ (by fun_prop) fun y _ h0 => ?_)
      · exact hg_cont.comp (by fun_prop) fun y hy => ⟨by simp [hab], by simpa using hy⟩
      · have := congrArg Complex.re h0; simp at this; linarith
    have hmL_cont : ContinuousOn mL_fun (Set.Icc (-L) L) := by
      refine ContinuousOn.mul continuousOn_const
        ((ContinuousOn.mul continuousOn_const (ContinuousOn.norm ?_)).add continuousOn_const)
      intro y hy
      have hypos : 0 < y + γ := by linarith [hy.1]
      have hne1 : ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I) ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have hlin : Continuous (fun t : ℝ => (1 / 2 : ℂ) + ((t + γ : ℝ) : ℂ) * I) := by fun_prop
      exact (ContinuousAt.comp (g := riemannZeta)
        (f := fun t : ℝ => (1 / 2 : ℂ) + ((t + γ : ℝ) : ℂ) * I)
        (differentiableAt_riemannZeta hne1).continuousAt hlin.continuousAt).continuousWithinAt
    have hhL_le_mL : ∀ y ∈ Set.Icc (-L) L, hL_fun y ≤ mL_fun y := by
      intro y _
      dsimp [hL_fun, mL_fun, g]
      let z : ℂ := (a : ℂ) + (y : ℂ) * I
      have hz_norm : (1 / 8 : ℝ) ≤ ‖z‖ := by
        calc (1 / 8 : ℝ) ≤ -a := by linarith
          _ ≤ |a| := neg_le_abs a
          _ = |z.re| := by simp [z]
          _ ≤ ‖z‖ := Complex.abs_re_le_norm z
      have hexp_le3 : ‖Complex.exp (z ^ 2)‖ ≤ 3 := by
        rw [Complex.norm_exp]
        have hre2 : (z ^ 2).re = a ^ 2 - y ^ 2 := by
          rw [sq, mul_re]; simp [z]; ring
        have ha2 : a ^ 2 ≤ 1 := by nlinarith only [ha_le, ha_gt]
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hsub_le1 : a ^ 2 - y ^ 2 ≤ 1 := by nlinarith only [ha2, sq_nonneg y]
        exact (Real.exp_le_exp.mpr (by rw [hre2]; exact hsub_le1)).trans he3
      have hY_le : ‖(Y : ℂ) ^ z‖ ≤ U ^ (1 - 2 * σ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]
        have hz_re : z.re = 1 / 2 - β := by simp [z, a]
        rw [hz_re]
        dsimp [Y]
        rw [← Real.rpow_natCast U 2, ← Real.rpow_mul hU_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hU_ge1 (by push_cast; linarith)
      have hρz_eq : ρ + z = (1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I := by
        rw [hρ_eq]
        dsimp [z, a]
        push_cast
        ring
      rw [hρz_eq, norm_div, norm_mul, norm_mul]
      have hmoeb_half : ‖moebiusPoly X ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ ≤
          2 * U ^ (1 / 2 : ℝ) :=
        (norm_moebiusPoly_half_le X (y + γ)).trans (by gcongr)
      have hzm_le :
          ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I) *
              moebiusPoly X ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I) - 1‖ ≤
            2 * U ^ (1 / 2 : ℝ) *
              ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ + 1 := by
        calc ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I) *
                moebiusPoly X ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I) - 1‖
            ≤ ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ *
                ‖moebiusPoly X ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ + 1 := by
              have h1 := norm_sub_le
                (riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I) *
                  moebiusPoly X ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)) 1
              rwa [norm_mul, norm_one] at h1
          _ ≤ ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ * (2 * U ^ (1 / 2 : ℝ)) + 1 :=
              add_le_add_left
                (mul_le_mul_of_nonneg_left hmoeb_half (norm_nonneg _)) _
          _ = 2 * U ^ (1 / 2 : ℝ) *
                ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ + 1 := by ring
      have hdiv8 : ∀ t : ℝ, 0 ≤ t → t / ‖z‖ ≤ 8 * t := by
        intro t ht
        have h1 := div_le_div_of_nonneg_left ht (by norm_num : (0 : ℝ) < 1 / 8) hz_norm
        linarith
      calc ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I) *
              moebiusPoly X ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I) - 1‖ *
            ‖Complex.exp (z ^ 2)‖ * ‖(Y : ℂ) ^ z‖ / ‖z‖
          ≤ 8 * (‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I) *
              moebiusPoly X ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I) - 1‖ *
            ‖Complex.exp (z ^ 2)‖ * ‖(Y : ℂ) ^ z‖) := hdiv8 _ (by positivity)
        _ ≤ 8 * ((2 * U ^ (1 / 2 : ℝ) *
              ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ + 1) *
            3 * U ^ (1 - 2 * σ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul hzm_le hexp_le3 (norm_nonneg _) (by positivity))
                hY_le (norm_nonneg _) (by positivity)) (by norm_num)
        _ = 24 * U ^ (1 - 2 * σ) *
              (2 * U ^ (1 / 2 : ℝ) *
                ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ + 1) := by ring
    have hint_hL : IntervalIntegrable hL_fun volume (-L) L :=
      (by rwa [Set.uIcc_of_le hmLL] : ContinuousOn hL_fun (Set.uIcc (-L) L)).intervalIntegrable
    have hint_mL : IntervalIntegrable mL_fun volume (-L) L :=
      (by rwa [Set.uIcc_of_le hmLL] : ContinuousOn mL_fun (Set.uIcc (-L) L)).intervalIntegrable
    have hnorm_I_left : ‖I_left‖ ≤ ∫ y : ℝ in (-L)..L, mL_fun y :=
      (intervalIntegral.norm_integral_le_integral_norm hmLL).trans
        (intervalIntegral.integral_mono_on hmLL hint_hL hint_mL hhL_le_mL)
    have hcs := sq_intervalIntegral_le_mul_integral_sq hmLL hmL_cont
    have hsq_I_left : ‖I_left‖ ^ 2 ≤ (2 * L) * ∫ y : ℝ in (-L)..L, (mL_fun y) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg I_left) hnorm_I_left 2
      rw [show L - -L = 2 * L by ring] at hcs
      exact h1.trans hcs
    have hFL_shift_cont : ContinuousOn (fun y : ℝ => FL (y + γ)) (Set.Icc (-L) L) := by
      intro y hy
      have hypos : 0 < y + γ := by linarith [hy.1]
      have hne1 : ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I) ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have hlin : Continuous (fun t : ℝ => (1 / 2 : ℂ) + ((t + γ : ℝ) : ℂ) * I) := by fun_prop
      have hc1 : ContinuousAt (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + ((t + γ : ℝ) : ℂ) * I)‖ ^ 2) y :=
        ((ContinuousAt.comp (g := riemannZeta)
          (f := fun t : ℝ => (1 / 2 : ℂ) + ((t + γ : ℝ) : ℂ) * I)
          (differentiableAt_riemannZeta hne1).continuousAt hlin.continuousAt).norm).pow 2
      exact hc1.continuousWithinAt
    have hmL_sq_le : ∀ y ∈ Set.Icc (-L) L,
        (mL_fun y) ^ 2 ≤
          4608 * U ^ (3 - 4 * σ) * FL (y + γ) + 1152 * U ^ (2 - 4 * σ) := by
      intro y _
      dsimp [mL_fun, FL]
      have hU2 : (U ^ (1 - 2 * σ)) ^ 2 = U ^ (2 - 4 * σ) := by
        rw [sq, ← Real.rpow_add hU_pos]; congr 1; ring
      have hU3 : U ^ (2 - 4 * σ) * (U ^ (1 / 2 : ℝ)) ^ 2 = U ^ (3 - 4 * σ) := by
        rw [sq, ← Real.rpow_add hU_pos, ← Real.rpow_add hU_pos]; congr 1; ring
      have hquad : (2 * U ^ (1 / 2 : ℝ) *
          ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ + 1) ^ 2 ≤
          8 * (U ^ (1 / 2 : ℝ)) ^ 2 *
            ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ ^ 2 + 2 := by
        nlinarith only [sq_nonneg (2 * U ^ (1 / 2 : ℝ) *
          ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ - 1)]
      calc (24 * U ^ (1 - 2 * σ) *
              (2 * U ^ (1 / 2 : ℝ) *
                ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ + 1)) ^ 2
          = 576 * (U ^ (1 - 2 * σ)) ^ 2 *
              (2 * U ^ (1 / 2 : ℝ) *
                ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ + 1) ^ 2 := by ring
        _ ≤ 576 * U ^ (2 - 4 * σ) *
              (8 * (U ^ (1 / 2 : ℝ)) ^ 2 *
                ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ ^ 2 + 2) := by
            rw [hU2]
            exact mul_le_mul_of_nonneg_left hquad (by positivity)
        _ = 4608 * (U ^ (2 - 4 * σ) * (U ^ (1 / 2 : ℝ)) ^ 2) *
              ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ ^ 2 +
            1152 * U ^ (2 - 4 * σ) := by ring
        _ = 4608 * U ^ (3 - 4 * σ) *
              ‖riemannZeta ((1 / 2 : ℂ) + ((y + γ : ℝ) : ℂ) * I)‖ ^ 2 +
            1152 * U ^ (2 - 4 * σ) := by rw [hU3]
    have hint_mL2 : IntervalIntegrable (fun y => (mL_fun y) ^ 2) volume (-L) L := by
      have hc : ContinuousOn (fun y => (mL_fun y) ^ 2) (Set.uIcc (-L) L) := by
        rw [Set.uIcc_of_le hmLL]
        exact hmL_cont.pow 2
      exact hc.intervalIntegrable
    have hint_FLc : IntervalIntegrable
        (fun y => 4608 * U ^ (3 - 4 * σ) * FL (y + γ)) volume (-L) L :=
      ((by rwa [Set.uIcc_of_le hmLL] :
        ContinuousOn (fun y => FL (y + γ)) (Set.uIcc (-L) L)).const_mul _).intervalIntegrable
    have hmono_L := intervalIntegral.integral_mono_on hmLL hint_mL2
      (hint_FLc.add intervalIntegrable_const) hmL_sq_le
    rw [intervalIntegral.integral_add hint_FLc intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_comp_add_right FL γ,
      show -L + γ = γ - L by ring, show L + γ = γ + L by ring,
      show L - -L = 2 * L by ring] at hmono_L
    have hsmall_term : (2 * L) * ((2 * L) * (1152 * U ^ (2 - 4 * σ))) ≤ 1 / 16 := by
      have hU_neg : U ^ (2 - 4 * σ) ≤ U ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hU_ge1 (by linarith only [hσ_lo])
      have hL7_le_Uhalf : (L / 14) ^ 7 ≤ U ^ (1 / 2 : ℝ) := by
        have h1 : L / 14 ≤ Real.exp (L / 14) := by
          linarith [Real.add_one_le_exp (L / 14)]
        have hpow : (Real.exp (L / 14)) ^ 7 = U ^ (1 / 2 : ℝ) := by
          rw [← Real.exp_nat_mul, show (7 : ℕ) * (L / 14) = L / 2 by push_cast; ring,
            Real.rpow_def_of_pos hU_pos]
          change Real.exp (L / 2) = Real.exp (L * (1 / 2))
          congr 1; ring
        rw [← hpow]
        exact pow_le_pow_left₀ (by positivity) h1 7
      have h73728 : 73728 * L ^ 2 ≤ U ^ (1 / 2 : ℝ) := by
        have h500 : 73728 * L ^ 2 ≤ (L / 14) ^ 7 := by
          have hL5 : (500 : ℝ) ^ 5 ≤ L ^ 5 :=
            pow_le_pow_left₀ (by norm_num) hL_ge500 5
          have hnum : (73728 : ℝ) * 14 ^ 7 ≤ 500 ^ 5 := by norm_num
          have hcoef : (73728 : ℝ) ≤ L ^ 5 / 14 ^ 7 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 14 ^ 7)]
            exact le_trans hnum hL5
          calc 73728 * L ^ 2 ≤ (L ^ 5 / 14 ^ 7) * L ^ 2 :=
                mul_le_mul_of_nonneg_right hcoef (sq_nonneg L)
            _ = (L / 14) ^ 7 := by ring
        exact h500.trans hL7_le_Uhalf
      have hprod1 : U ^ (1 / 2 : ℝ) * U ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hU_pos]; norm_num
      have hmul_inv := mul_le_mul_of_nonneg_right h73728 (Real.rpow_nonneg hU_pos.le (-(1 / 2 : ℝ)))
      rw [hprod1] at hmul_inv
      have hmul_neg := mul_le_mul_of_nonneg_left hU_neg (by positivity : 0 ≤ 4608 * L ^ 2)
      have hrew_a : (2 * L) * ((2 * L) * (1152 * U ^ (2 - 4 * σ))) =
          (4608 * L ^ 2) * U ^ (2 - 4 * σ) := by ring
      have hrew_b : 73728 * L ^ 2 * U ^ (-(1 / 2 : ℝ)) =
          16 * ((4608 * L ^ 2) * U ^ (-(1 / 2 : ℝ))) := by ring
      linarith only [hmul_inv, hmul_neg, hrew_a, hrew_b]
    have hmul_2L := mul_le_mul_of_nonneg_left hmono_L (by positivity : 0 ≤ 2 * L)
    linarith only [hsq_I_left, hmul_2L, hsmall_term]
  -- 3b. Cauchy-Schwarz on I_right
  have hI_right_sq : ‖I_right‖ ^ 2 ≤
      1458 * L ^ 3 * U ^ (4 * (1 - σ)) * (∫ u : ℝ in (γ - L)..(γ + L), FR u) := by
    let hR_fun : ℝ → ℝ := fun y => ‖g ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)‖
    let mR_fun : ℝ → ℝ := fun y =>
      27 * L * U ^ (2 - 2 * σ) *
        ‖riemannZeta ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) *
          moebiusPoly X ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) - 1‖
    have hmLL : -L ≤ L := by linarith
    have hg_cont : ContinuousOn g (Icc a b ×ℂ Icc (-L) L) := (hg_diff.mono hrect_V).continuousOn
    have hhR_cont : ContinuousOn hR_fun (Set.Icc (-L) L) := by
      refine ContinuousOn.norm (ContinuousOn.div ?_ (by fun_prop) fun y _ h0 => ?_)
      · exact hg_cont.comp (by fun_prop) fun y hy => ⟨by simp [hab], by simpa using hy⟩
      · have := congrArg Complex.re h0; simp at this; linarith
    have hFR_cont_all : Continuous (fun u : ℝ =>
        riemannZeta ((σ₁ : ℂ) + (u : ℂ) * I) *
          moebiusPoly X ((σ₁ : ℂ) + (u : ℂ) * I) - 1) := by
      refine Continuous.sub (Continuous.mul ?_ ?_) continuous_const
      · refine continuous_iff_continuousAt.mpr fun u => ?_
        have hne1 : ((σ₁ : ℂ) + (u : ℂ) * I) ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp [σ₁] at this; linarith
        have hlin : Continuous (fun t : ℝ => (σ₁ : ℂ) + (t : ℂ) * I) := by fun_prop
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun t : ℝ => (σ₁ : ℂ) + (t : ℂ) * I)
          (differentiableAt_riemannZeta hne1).continuousAt hlin.continuousAt
      · exact (differentiable_moebiusPoly X).continuous.comp (by fun_prop)
    have hmR_cont : Continuous mR_fun :=
      continuous_const.mul ((hFR_cont_all.comp (continuous_id.add continuous_const)).norm)
    have hhR_le_mR : ∀ y ∈ Set.Icc (-L) L, hR_fun y ≤ mR_fun y := by
      intro y _
      dsimp [hR_fun, mR_fun, g]
      let z : ℂ := (b : ℂ) + (y : ℂ) * I
      have hz_norm : 1 / L ≤ ‖z‖ := by
        calc 1 / L ≤ b := hb_ge.le
          _ ≤ |b| := le_abs_self b
          _ = |z.re| := by simp [z]
          _ ≤ ‖z‖ := Complex.abs_re_le_norm z
      have hexp_le3 : ‖Complex.exp (z ^ 2)‖ ≤ 3 := by
        rw [Complex.norm_exp]
        have hre2 : (z ^ 2).re = b ^ 2 - y ^ 2 := by
          rw [sq, mul_re]; simp [z]; ring
        have hb2 : b ^ 2 ≤ 1 := by nlinarith only [hb_pos, hb_le_half]
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hsub_le1 : b ^ 2 - y ^ 2 ≤ 1 := by nlinarith only [hb2, sq_nonneg y]
        exact (Real.exp_le_exp.mpr (by rw [hre2]; exact hsub_le1)).trans he3
      have hY_le : ‖(Y : ℂ) ^ z‖ ≤ 9 * U ^ (2 - 2 * σ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]
        have hz_re : z.re = 1 + 1 / L - β := by simp [z, b, σ₁]
        rw [hz_re]
        dsimp [Y]
        rw [← Real.rpow_natCast U 2, ← Real.rpow_mul hU_pos.le,
          show ((2 : ℕ) : ℝ) * (1 + 1 / L - β) = (2 / L) + (2 - 2 * β) by push_cast; ring,
          Real.rpow_add hU_pos]
        have he2_eq : U ^ (2 / L) = Real.exp 2 := by
          have hmul2 : Real.log U * (2 / L) = 2 := by
            change L * (2 / L) = 2
            exact mul_div_cancel₀ 2 hL_pos.ne'
          rw [Real.rpow_def_of_pos hU_pos, hmul2]
        have he2_le9 : Real.exp 2 ≤ 9 := by
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
          rw [hsq]
          nlinarith only [he3, Real.exp_pos 1]
        have hU_exp : U ^ (2 - 2 * β) ≤ U ^ (2 - 2 * σ) :=
          Real.rpow_le_rpow_of_exponent_le hU_ge1 (by linarith)
        rw [he2_eq]
        exact mul_le_mul he2_le9 hU_exp (Real.rpow_nonneg hU_pos.le _) (by norm_num)
      have hρz_eq : ρ + z = (σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I := by
        rw [hρ_eq]
        dsimp [z, b]
        push_cast
        ring
      rw [hρz_eq, norm_div, norm_mul, norm_mul]
      have hdivL : ∀ t : ℝ, 0 ≤ t → t / ‖z‖ ≤ L * t := by
        intro t ht
        have h1 := div_le_div_of_nonneg_left ht (div_pos zero_lt_one hL_pos) hz_norm
        rw [div_div_eq_mul_div, div_one] at h1
        linarith
      calc ‖riemannZeta ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) *
              moebiusPoly X ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) - 1‖ *
            ‖Complex.exp (z ^ 2)‖ * ‖(Y : ℂ) ^ z‖ / ‖z‖
          ≤ L * (‖riemannZeta ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) *
              moebiusPoly X ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) - 1‖ *
            ‖Complex.exp (z ^ 2)‖ * ‖(Y : ℂ) ^ z‖) := hdivL _ (by positivity)
        _ ≤ L * (‖riemannZeta ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) *
              moebiusPoly X ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) - 1‖ *
            3 * (9 * U ^ (2 - 2 * σ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul
                (mul_le_mul_of_nonneg_left hexp_le3 (norm_nonneg _))
                hY_le (norm_nonneg _) (by positivity))
              hL_pos.le
        _ = 27 * L * U ^ (2 - 2 * σ) *
              ‖riemannZeta ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) *
                moebiusPoly X ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) - 1‖ := by ring
    have hint_hR : IntervalIntegrable hR_fun volume (-L) L :=
      (by rwa [Set.uIcc_of_le hmLL] : ContinuousOn hR_fun (Set.uIcc (-L) L)).intervalIntegrable
    have hnorm_I_right : ‖I_right‖ ≤ ∫ y : ℝ in (-L)..L, mR_fun y :=
      (intervalIntegral.norm_integral_le_integral_norm hmLL).trans
        (intervalIntegral.integral_mono_on hmLL hint_hR
          (hmR_cont.intervalIntegrable (μ := volume) (-L) L) hhR_le_mR)
    have hcs := sq_intervalIntegral_le_mul_integral_sq hmLL hmR_cont.continuousOn
    have hsq_I_right : ‖I_right‖ ^ 2 ≤ (2 * L) * ∫ y : ℝ in (-L)..L, (mR_fun y) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg I_right) hnorm_I_right 2
      rw [show L - -L = 2 * L by ring] at hcs
      exact h1.trans hcs
    have hmR_sq_eq : ∀ y : ℝ,
        (mR_fun y) ^ 2 = (729 * L ^ 2 * U ^ (4 * (1 - σ))) * FR (y + γ) := by
      intro y
      have hU4 : (U ^ (2 - 2 * σ)) ^ 2 = U ^ (4 * (1 - σ)) := by
        rw [sq, ← Real.rpow_add hU_pos]; congr 1; ring
      change (27 * L * U ^ (2 - 2 * σ) *
          ‖riemannZeta ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) *
            moebiusPoly X ((σ₁ : ℂ) + ((y + γ : ℝ) : ℂ) * I) - 1‖) ^ 2 =
        (729 * L ^ 2 * U ^ (4 * (1 - σ))) * FR (y + γ)
      rw [mul_pow, show (27 * L * U ^ (2 - 2 * σ)) ^ 2 = 729 * L ^ 2 * (U ^ (2 - 2 * σ)) ^ 2 by ring,
        hU4]
    have hint_congr : (∫ y : ℝ in (-L)..L, (mR_fun y) ^ 2) =
        ∫ y : ℝ in (-L)..L, (729 * L ^ 2 * U ^ (4 * (1 - σ))) * FR (y + γ) :=
      intervalIntegral.integral_congr fun y _ => hmR_sq_eq y
    rw [hint_congr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right FR γ,
      show -L + γ = γ - L by ring, show L + γ = γ + L by ring] at hsq_I_right
    have hrew_R : (2 * L) * ((729 * L ^ 2 * U ^ (4 * (1 - σ))) *
        ∫ x : ℝ in (γ - L)..(γ + L), FR x) =
        1458 * L ^ 3 * U ^ (4 * (1 - σ)) * ∫ u : ℝ in (γ - L)..(γ + L), FR u := by ring
    linarith only [hsq_I_right, hrew_R]
  linarith only [hsq_vert, hI_left_sq, hI_right_sq]

/-- Carlson's $L^2$ zero-density bound on a dyadic upper-half-plane box `[σ, 1] × [U, 2 * U]`
for `5 / 8 ≤ σ ≤ 1` and `U ≥ Real.exp 500`. -/
theorem carlson_dyadic_upper_box {σ U : ℝ} (hσ_lo : 5 / 8 ≤ σ) (_hσ_hi : σ ≤ 1)
    (hU : Real.exp 500 ≤ U) :
    (((riemannZetaZeros ∩ {s : ℂ | σ ≤ s.re ∧ U ≤ s.im ∧ s.im ≤ 2 * U}).ncard : ℕ) : ℝ) ≤
      (2 ^ 42 : ℝ) * U ^ (4 * (1 - σ)) * (Real.log U) ^ 13 := by
  set L : ℝ := Real.log U
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.exp_pos 500) hU
  have hL_ge500 : 500 ≤ L := by
    have hl := Real.log_le_log (Real.exp_pos 500) hU
    rwa [Real.log_exp] at hl
  have hL_pos : 0 < L := by linarith
  have hU_exp20 : Real.exp 20 ≤ U :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) hU
  have hL_le_halfU : L ≤ U / 2 := by
    have h1 : 1 + L / 2 ≤ Real.exp (L / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (L / 2)
    have h2 : (1 + L / 2) ^ 2 ≤ U := by
      have hsq : (Real.exp (L / 2)) ^ 2 = U := by
        rw [sq, ← Real.exp_add, show L / 2 + L / 2 = L by ring, Real.exp_log hU_pos]
      rw [← hsq]
      exact pow_le_pow_left₀ (by positivity) h1 2
    nlinarith only [h2, hL_ge500]
  set X : ℕ := ⌊U⌋₊
  set σ₁ : ℝ := 1 + 1 / L
  set A : ℝ := U - L
  set B : ℝ := 2 * U + L
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  -- 1. Finiteness of Z_set and 2 * L-separated subset extraction
  let Z_set : Set ℂ := riemannZetaZeros ∩ {s : ℂ | σ ≤ s.re ∧ U ≤ s.im ∧ s.im ≤ 2 * U}
  have hZ_sub_compact : Z_set ⊆ (Icc (5 / 8 : ℝ) 1 ×ℂ Icc U (2 * U)) ∩ riemannZetaZeros := by
    intro ρ ⟨hρz, hρσ, hρU1, hρU2⟩
    have hρ_lt1 : ρ.re < 1 := by
      by_contra hge1
      push Not at hge1
      exact riemannZeta_ne_zero_of_one_le_re hge1 hρz
    exact ⟨⟨⟨le_trans hσ_lo hρσ, hρ_lt1.le⟩, ⟨hρU1, hρU2⟩⟩, hρz⟩
  have hZ_fin : Z_set.Finite :=
    ((isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite).subset hZ_sub_compact
  let Z : Finset ℂ := hZ_fin.toFinset
  have hZ_card : (Z_set.ncard : ℝ) = (Z.card : ℝ) := by
    dsimp [Z]
    exact_mod_cast Set.ncard_eq_toFinset_card Z_set hZ_fin
  obtain ⟨S_sep, hS_sub, hS_sep, hS_cov⟩ := exists_im_separated_subset (D := 2 * L) (by positivity) Z
  -- 2. Every 2 * L-window around x ∈ S_sep contains at most 200 * L ^ 2 zeros of Z
  have hZ_le_S : (Z.card : ℝ) ≤ (200 * L ^ 2) * (S_sep.card : ℝ) := by
    let win : ℂ → Finset ℂ := fun x => Z.filter (fun z => |z.im - x.im| ≤ 2 * L)
    have hcov_union : Z ⊆ S_sep.biUnion win := by
      intro z hz
      obtain ⟨x, hxS, hlt⟩ := hS_cov z hz
      exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨hz, hlt.le⟩⟩
    have hwin_le : ∀ x ∈ S_sep, ((win x).card : ℝ) ≤ 200 * L ^ 2 := by
      intro x hxS
      have hxZ : x ∈ Z_set := (Set.Finite.mem_toFinset hZ_fin).mp (hS_sub hxS)
      obtain ⟨_, _, hxU1, hxU2⟩ := hxZ
      let K_box : ℕ := ⌈2 * L⌉₊ + 2
      let J_box : Finset ℤ := Finset.Icc (-(K_box : ℤ)) (K_box : ℤ)
      let gbox : ℤ → Finset ℂ := fun m =>
        (unit_box_riemannZetaZeros_ncard_le (x.im + (m : ℝ))).1.toFinset
      have hwin_sub : win x ⊆ J_box.biUnion gbox := by
        intro z hz
        obtain ⟨hzZ, hzim⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzz, hzσ, _, _⟩ := (Set.Finite.mem_toFinset hZ_fin).mp hzZ
        have hz_lt1 : z.re < 1 := by
          by_contra hge1
          push Not at hge1
          exact riemannZeta_ne_zero_of_one_le_re hge1 hzz
        let m : ℤ := ⌊z.im - x.im⌋
        have hm_lo : (m : ℝ) ≤ z.im - x.im := Int.floor_le _
        have hm_hi : z.im - x.im < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have hm_mem : m ∈ J_box := by
          rw [Finset.mem_Icc]
          have hceil : 2 * L ≤ (⌈2 * L⌉₊ : ℝ) := Nat.le_ceil _
          have hK_ge : 2 * L + 2 ≤ ((K_box : ℤ) : ℝ) := by dsimp [K_box]; push_cast; linarith
          have hzim' := abs_le.mp hzim
          have h1 : (-((K_box : ℤ)) : ℝ) < (m : ℝ) + 1 := by linarith
          have h2 : (m : ℝ) < ((K_box : ℤ) : ℝ) := by linarith
          have h1z : -(K_box : ℤ) < m + 1 := by exact_mod_cast h1
          have h2z : m < (K_box : ℤ) := by exact_mod_cast h2
          omega
        refine Finset.mem_biUnion.mpr ⟨m, hm_mem, ?_⟩
        dsimp [gbox]
        rw [Set.Finite.mem_toFinset]
        exact ⟨hzz, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hJ_card : (J_box.card : ℝ) ≤ 5 * L := by
        have hc : J_box.card = 2 * K_box + 1 := by
          dsimp [J_box]; rw [Int.card_Icc]; omega
        have hK_le : (K_box : ℝ) ≤ 2 * L + 3 := by
          dsimp [K_box]; push_cast
          have h1 : (⌈2 * L⌉₊ : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
          linarith
        have hcr : (J_box.card : ℝ) = 2 * (K_box : ℝ) + 1 := by exact_mod_cast hc
        linarith
      have hgbox_le : ∀ m ∈ J_box, ((gbox m).card : ℝ) ≤ 40 * L := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hK_le : (K_box : ℝ) ≤ 2 * L + 3 := by
          dsimp [K_box]; push_cast
          have h1 : (⌈2 * L⌉₊ : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
          linarith
        have hm1 : -((K_box : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        have hm2 : (m : ℝ) ≤ ((K_box : ℤ) : ℝ) := by exact_mod_cast hm.2
        rw [Int.cast_natCast] at hm1 hm2
        have ht_le : |x.im + (m : ℝ)| + 20 ≤ U ^ 2 := by
          have h1 : |x.im + (m : ℝ)| ≤ 2 * U + 2 * L + 3 :=
            (abs_add_le _ _).trans (by
              rw [abs_of_nonneg (by linarith)]
              have hm_abs : |(m : ℝ)| ≤ 2 * L + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
              linarith)
          have hU5 : 20 ≤ U := by linarith
          nlinarith only [h1, hL_le_halfU, hU5]
        have hlog_le : Real.log (|x.im + (m : ℝ)| + 20) ≤ 2 * L := by
          have hl := Real.log_le_log (by positivity) ht_le
          rw [Real.log_pow] at hl
          push_cast at hl
          linarith
        have hb := (unit_box_riemannZetaZeros_ncard_le (x.im + (m : ℝ))).2
        have hce : (gbox m).card = _ :=
          (Set.ncard_eq_toFinset_card _ (unit_box_riemannZetaZeros_ncard_le (x.im + (m : ℝ))).1).symm
        have hcer : ((gbox m).card : ℝ) ≤ 16 * Real.log (|x.im + (m : ℝ)| + 20) := by
          rw [hce]; exact hb
        linarith
      have hcard_nat : (win x).card ≤ ∑ m ∈ J_box, (gbox m).card :=
        (Finset.card_le_card hwin_sub).trans Finset.card_biUnion_le
      calc ((win x).card : ℝ)
          ≤ ∑ m ∈ J_box, ((gbox m).card : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ ∑ _m ∈ J_box, (40 * L) := Finset.sum_le_sum hgbox_le
        _ = (J_box.card : ℝ) * (40 * L) := by simp
        _ ≤ (5 * L) * (40 * L) := mul_le_mul_of_nonneg_right hJ_card (by positivity)
        _ = 200 * L ^ 2 := by ring
    have hZ_nat : Z.card ≤ ∑ x ∈ S_sep, (win x).card :=
      (Finset.card_le_card hcov_union).trans Finset.card_biUnion_le
    calc (Z.card : ℝ)
        ≤ ∑ x ∈ S_sep, ((win x).card : ℝ) := by exact_mod_cast hZ_nat
      _ ≤ ∑ _x ∈ S_sep, (200 * L ^ 2) := Finset.sum_le_sum hwin_le
      _ = (200 * L ^ 2) * (S_sep.card : ℝ) := by simp [mul_comm]
  -- 3. Per-zero Gaussian rectangle Cauchy bound for each ρ ∈ S_sep
  let FL : ℝ → ℝ := fun u => ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2
  let FR : ℝ → ℝ := fun u =>
    ‖riemannZeta ((σ₁ : ℂ) + (u : ℂ) * I) * moebiusPoly X ((σ₁ : ℂ) + (u : ℂ) * I) - 1‖ ^ 2
  have hper_zero : ∀ ρ ∈ S_sep,
      (7 / 32 : ℝ) ≤
        9216 * L * U ^ (3 - 4 * σ) * (∫ u : ℝ in (ρ.im - L)..(ρ.im + L), FL u) +
          1458 * L ^ 3 * U ^ (4 * (1 - σ)) * (∫ u : ℝ in (ρ.im - L)..(ρ.im + L), FR u) := by
    intro ρ hρS
    obtain ⟨hρ_zero, hρ_σ, hρ_U1, hρ_U2⟩ := (Set.Finite.mem_toFinset hZ_fin).mp (hS_sub hρS)
    exact carlson_per_zero_gaussian_rect hσ_lo hU hρ_zero hρ_σ hρ_U1 hρ_U2
  -- 4. Sum per-zero inequality over S_sep and apply both global mean-square bounds
  have hFL_cont : ContinuousOn FL (Set.Icc A B) := by
    intro u hu
    obtain ⟨huA, _⟩ := hu
    have hupos : 0 < u := by dsimp [A] at huA; linarith
    have hne1 : ((1 / 2 : ℂ) + (u : ℂ) * I) ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hlin : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) := by fun_prop
    exact (((ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I)
      (differentiableAt_riemannZeta hne1).continuousAt hlin.continuousAt).norm).pow 2).continuousWithinAt
  have hFR_cont : ContinuousOn FR (Set.Icc A B) := by
    refine Continuous.continuousOn (Continuous.pow (Continuous.norm (Continuous.sub (Continuous.mul ?_ ?_) continuous_const)) 2)
    · refine continuous_iff_continuousAt.mpr fun u => ?_
      have hne1 : ((σ₁ : ℂ) + (u : ℂ) * I) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp [σ₁] at this; linarith
      have hlin : Continuous (fun t : ℝ => (σ₁ : ℂ) + (t : ℂ) * I) := by fun_prop
      exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (σ₁ : ℂ) + (t : ℂ) * I)
        (differentiableAt_riemannZeta hne1).continuousAt hlin.continuousAt
    · exact (differentiable_moebiusPoly X).continuous.comp (by fun_prop)
  have hS_AB : ∀ ρ ∈ S_sep, A ≤ ρ.im - L ∧ ρ.im + L ≤ B := by
    intro ρ hρS
    obtain ⟨_, _, h1, h2⟩ := (Set.Finite.mem_toFinset hZ_fin).mp (hS_sub hρS)
    exact ⟨by dsimp [A]; linarith, by dsimp [B]; linarith⟩
  have hsum_FL := sum_separated_intervalIntegral_le hL_pos hAB hFL_cont
    (fun _ _ => sq_nonneg _) S_sep hS_AB hS_sep
  have hsum_FR := sum_separated_intervalIntegral_le hL_pos hAB hFR_cont
    (fun _ _ => sq_nonneg _) S_sep hS_AB hS_sep
  have hglob_FL : (∫ u : ℝ in A..B, FL u) ≤ 70000 * U * L :=
    integral_norm_sq_riemannZeta_half_le hU_exp20
  have hglob_FR : (∫ u : ℝ in A..B, FR u) ≤ 5000 * L ^ 8 :=
    integral_norm_sq_zeta_mul_moebiusPoly_sub_one_le hU_exp20
  have hsum_per := Finset.sum_le_sum hper_zero
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_per
  have hU3_mul : U ^ (3 - 4 * σ) * U = U ^ (4 * (1 - σ)) := by
    calc U ^ (3 - 4 * σ) * U = U ^ (3 - 4 * σ) * U ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = U ^ ((3 - 4 * σ) + 1) := by rw [← Real.rpow_add hU_pos]
      _ = U ^ (4 * (1 - σ)) := by congr 1; ring
  have hL_term : 9216 * L * U ^ (3 - 4 * σ) * (∑ ρ ∈ S_sep, ∫ u : ℝ in (ρ.im - L)..(ρ.im + L), FL u) ≤
      645120000 * U ^ (4 * (1 - σ)) * L ^ 11 := by
    have hL2_11 : L ^ 2 ≤ L ^ 11 := pow_le_pow_right₀ (by linarith) (by omega)
    calc 9216 * L * U ^ (3 - 4 * σ) * (∑ ρ ∈ S_sep, ∫ u : ℝ in (ρ.im - L)..(ρ.im + L), FL u)
        ≤ 9216 * L * U ^ (3 - 4 * σ) * (70000 * U * L) :=
          mul_le_mul_of_nonneg_left (hsum_FL.trans hglob_FL) (by positivity)
      _ = 645120000 * (U ^ (3 - 4 * σ) * U) * L ^ 2 := by ring
      _ = 645120000 * U ^ (4 * (1 - σ)) * L ^ 2 := by rw [hU3_mul]
      _ ≤ 645120000 * U ^ (4 * (1 - σ)) * L ^ 11 :=
          mul_le_mul_of_nonneg_left hL2_11 (by positivity)
  have hR_term : 1458 * L ^ 3 * U ^ (4 * (1 - σ)) * (∑ ρ ∈ S_sep, ∫ u : ℝ in (ρ.im - L)..(ρ.im + L), FR u) ≤
      7290000 * U ^ (4 * (1 - σ)) * L ^ 11 := by
    calc 1458 * L ^ 3 * U ^ (4 * (1 - σ)) * (∑ ρ ∈ S_sep, ∫ u : ℝ in (ρ.im - L)..(ρ.im + L), FR u)
        ≤ 1458 * L ^ 3 * U ^ (4 * (1 - σ)) * (5000 * L ^ 8) :=
          mul_le_mul_of_nonneg_left (hsum_FR.trans hglob_FR) (by positivity)
      _ = 7290000 * U ^ (4 * (1 - σ)) * L ^ 11 := by ring
  have hS_bound : (S_sep.card : ℝ) ≤ 3000000000 * U ^ (4 * (1 - σ)) * L ^ 11 := by
    have h732 : (S_sep.card : ℝ) * (7 / 32 : ℝ) ≤ 652410000 * U ^ (4 * (1 - σ)) * L ^ 11 := by
      linarith only [hsum_per, hL_term, hR_term]
    linarith
  rw [hZ_card]
  calc (Z.card : ℝ)
      ≤ (200 * L ^ 2) * (S_sep.card : ℝ) := hZ_le_S
    _ ≤ (200 * L ^ 2) * (3000000000 * U ^ (4 * (1 - σ)) * L ^ 11) :=
        mul_le_mul_of_nonneg_left hS_bound (by positivity)
    _ = 600000000000 * U ^ (4 * (1 - σ)) * L ^ 13 := by ring
    _ ≤ (2 ^ 42 : ℝ) * U ^ (4 * (1 - σ)) * L ^ 13 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hU_pos.le _))
          (by positivity)

private lemma carlson_dyadic_abs_box {σ U : ℝ} (hσ_lo : 5 / 8 ≤ σ) (hσ_hi : σ ≤ 1)
    (hU : Real.exp 500 ≤ U) :
    (((riemannZetaZeros ∩ {s : ℂ | σ ≤ s.re ∧ U ≤ |s.im| ∧ |s.im| ≤ 2 * U}).ncard : ℕ) : ℝ) ≤
      (2 ^ 43 : ℝ) * U ^ (4 * (1 - σ)) * (Real.log U) ^ 13 := by
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.exp_pos 500) hU
  let S_pos : Set ℂ := riemannZetaZeros ∩ {s : ℂ | σ ≤ s.re ∧ U ≤ s.im ∧ s.im ≤ 2 * U}
  let S_neg : Set ℂ := riemannZetaZeros ∩ {s : ℂ | σ ≤ s.re ∧ -2 * U ≤ s.im ∧ s.im ≤ -U}
  let S_abs : Set ℂ := riemannZetaZeros ∩ {s : ℂ | σ ≤ s.re ∧ U ≤ |s.im| ∧ |s.im| ≤ 2 * U}
  have hS_pos_fin : S_pos.Finite := by
    have hsub : S_pos ⊆ (Icc (5 / 8 : ℝ) 1 ×ℂ Icc U (2 * U)) ∩ riemannZetaZeros := by
      intro ρ ⟨hρz, hρσ, h1, h2⟩
      have hlt1 : ρ.re < 1 := by
        by_contra hge1; push Not at hge1; exact riemannZeta_ne_zero_of_one_le_re hge1 hρz
      exact ⟨⟨⟨le_trans hσ_lo hρσ, hlt1.le⟩, ⟨h1, h2⟩⟩, hρz⟩
    exact ((isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite).subset hsub
  have himg_neg : conj '' S_neg ⊆ S_pos := by
    rintro _ ⟨ρ, ⟨hρz, hρσ, h1, h2⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_riemannZetaZeros, riemannZeta_conj, hρz, map_zero]
    · simpa using hρσ
    · simp; linarith
    · simp; linarith
  have hS_neg_fin : S_neg.Finite := by
    have hinj : Set.InjOn (fun z : ℂ => conj z) S_neg :=
      fun _ _ _ _ h => star_injective h
    exact (hS_pos_fin.subset himg_neg).of_finite_image hinj
  have hneg_le_pos : S_neg.ncard ≤ S_pos.ncard := by
    calc S_neg.ncard = (conj '' S_neg).ncard :=
          (Set.ncard_image_of_injective S_neg star_injective).symm
      _ ≤ S_pos.ncard := Set.ncard_le_ncard himg_neg hS_pos_fin
  have hsub_union : S_abs ⊆ S_pos ∪ S_neg := by
    intro ρ ⟨hρz, hρσ, h1, h2⟩
    rcases le_total 0 ρ.im with hnn | hnp
    · rw [abs_of_nonneg hnn] at h1 h2
      exact Or.inl ⟨hρz, hρσ, h1, h2⟩
    · rw [abs_of_nonpos hnp] at h1 h2
      exact Or.inr ⟨hρz, hρσ, by linarith, by linarith⟩
  have habs_ncard : S_abs.ncard ≤ 2 * S_pos.ncard := by
    calc S_abs.ncard ≤ (S_pos ∪ S_neg).ncard :=
          Set.ncard_le_ncard hsub_union (hS_pos_fin.union hS_neg_fin)
      _ ≤ S_pos.ncard + S_neg.ncard := Set.ncard_union_le S_pos S_neg
      _ ≤ 2 * S_pos.ncard := by omega
  have hpos_bound := carlson_dyadic_upper_box hσ_lo hσ_hi hU
  calc ((S_abs.ncard : ℕ) : ℝ)
      ≤ 2 * ((S_pos.ncard : ℕ) : ℝ) := by exact_mod_cast habs_ncard
    _ ≤ 2 * ((2 ^ 42 : ℝ) * U ^ (4 * (1 - σ)) * (Real.log U) ^ 13) :=
        mul_le_mul_of_nonneg_left hpos_bound zero_le_two
    _ = (2 ^ 43 : ℝ) * U ^ (4 * (1 - σ)) * (Real.log U) ^ 13 := by ring

/-- **Carlson's $L^2$ Zero-Density Theorem (`carlson_zero_density`):**
There exist constants `C_Carl > 0` and `A_Carl : ℕ` such that for all `5 / 8 ≤ σ ≤ 1` and
`16 ≤ T`, the number of zeros `ρ` of `riemannZeta` in `[σ, 1] × [-T, T]` satisfies
`N(σ, T) ≤ C_Carl * T ^ (4 * (1 - σ)) * (Real.log T) ^ A_Carl`. -/
theorem carlson_zero_density :
    ∃ (C_Carl : ℝ) (A_Carl : ℕ), 0 < C_Carl ∧
      ∀ (σ T : ℝ), 5 / 8 ≤ σ → σ ≤ 1 → 16 ≤ T →
        (((riemannZetaZeros ∩ {s : ℂ | σ ≤ s.re ∧ |s.im| ≤ T}).ncard : ℕ) : ℝ) ≤
          C_Carl * T ^ (4 * (1 - σ)) * (Real.log T) ^ A_Carl := by
  let U₀ : ℝ := Real.exp 500
  have hU₀_pos : 0 < U₀ := Real.exp_pos 500
  let Z_base : Set ℂ :=
    (Icc (5 / 8 : ℝ) 1 ×ℂ Icc (-U₀) U₀) ∩ riemannZetaZeros
  have hZ_base_fin : Z_base.Finite :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite
  let C_base : ℝ := (Z_base.ncard : ℝ) + 1
  have hC_base_pos : 0 < C_base := by dsimp [C_base]; positivity
  refine ⟨C_base + (2 ^ 45 : ℝ), 14, by positivity, fun σ T hσ_lo hσ_hi hT => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  have hlogT_ge2 : (2 : ℝ) ≤ Real.log T := by
    have h16 : (2 : ℝ) ^ 4 ≤ T := by norm_num; linarith
    have hl := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith [half_le_log_two_local]
  have hpowT_ge1 : 1 ≤ T ^ (4 * (1 - σ)) :=
    Real.one_le_rpow hT_ge1 (by linarith)
  have hlog_pow_ge1 : 1 ≤ (Real.log T) ^ 14 :=
    one_le_pow₀ (by linarith)
  let Z_tot : Set ℂ := riemannZetaZeros ∩ {s : ℂ | σ ≤ s.re ∧ |s.im| ≤ T}
  by_cases hTU₀ : T ≤ U₀
  · have hsub : Z_tot ⊆ Z_base := by
      intro ρ ⟨hρz, hρσ, hρT⟩
      have hlt1 : ρ.re < 1 := by
        by_contra hge1; push Not at hge1; exact riemannZeta_ne_zero_of_one_le_re hge1 hρz
      have him := abs_le.mp (hρT.trans hTU₀)
      exact ⟨⟨⟨le_trans hσ_lo hρσ, hlt1.le⟩, him⟩, hρz⟩
    have hncard : (Z_tot.ncard : ℝ) ≤ C_base := by
      have h1 : Z_tot.ncard ≤ Z_base.ncard := Set.ncard_le_ncard hsub hZ_base_fin
      have h2 : (Z_tot.ncard : ℝ) ≤ (Z_base.ncard : ℝ) := by exact_mod_cast h1
      dsimp [C_base]
      linarith
    calc ((Z_tot.ncard : ℕ) : ℝ)
        ≤ C_base * 1 * 1 := by linarith
      _ ≤ (C_base + (2 ^ 45 : ℝ)) * T ^ (4 * (1 - σ)) * (Real.log T) ^ 14 := by
          have hc1 : C_base ≤ C_base + (2 ^ 45 : ℝ) := by norm_num
          exact mul_le_mul (mul_le_mul hc1 hpowT_ge1 zero_le_one (by positivity))
            hlog_pow_ge1 zero_le_one (by positivity)
  · push Not at hTU₀
    let m : ℕ := ⌊T / U₀⌋₊
    have hm_pos : 1 ≤ m := Nat.le_floor (by exact_mod_cast (one_le_div hU₀_pos).mpr hTU₀.le)
    let k : ℕ := Nat.log 2 m
    let block : ℕ → Set ℂ := fun j =>
      riemannZetaZeros ∩
        {s : ℂ | σ ≤ s.re ∧ U₀ * (2 : ℝ) ^ j ≤ |s.im| ∧ |s.im| ≤ 2 * (U₀ * (2 : ℝ) ^ j)}
    have hblock_fin : ∀ j : ℕ, (block j).Finite := by
      intro j
      let Uj : ℝ := U₀ * (2 : ℝ) ^ j
      have hsub : block j ⊆ (Icc (5 / 8 : ℝ) 1 ×ℂ Icc (-2 * Uj) (2 * Uj)) ∩ riemannZetaZeros := by
        intro ρ ⟨hρz, hρσ, _, h2⟩
        have hlt1 : ρ.re < 1 := by
          by_contra hge1; push Not at hge1; exact riemannZeta_ne_zero_of_one_le_re hge1 hρz
        have him := abs_le.mp h2
        exact ⟨⟨⟨le_trans hσ_lo hρσ, hlt1.le⟩, ⟨by linarith, by linarith⟩⟩, hρz⟩
      exact ((isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite).subset hsub
    have hcov_dyad : Z_tot ⊆ Z_base ∪ ⋃ j ∈ Finset.range (k + 1), block j := by
      intro ρ ⟨hρz, hρσ, hρT⟩
      by_cases hlow : |ρ.im| ≤ U₀
      · refine Or.inl ?_
        have hlt1 : ρ.re < 1 := by
          by_contra hge1; push Not at hge1; exact riemannZeta_ne_zero_of_one_le_re hge1 hρz
        exact ⟨⟨⟨le_trans hσ_lo hρσ, hlt1.le⟩, abs_le.mp hlow⟩, hρz⟩
      · push Not at hlow
        refine Or.inr ?_
        let r : ℕ := ⌊|ρ.im| / U₀⌋₊
        have hr_pos : 1 ≤ r := Nat.le_floor (by exact_mod_cast (one_le_div hU₀_pos).mpr hlow.le)
        have hr_le_m : r ≤ m :=
          Nat.floor_mono (div_le_div_of_nonneg_right hρT hU₀_pos.le)
        let j : ℕ := Nat.log 2 r
        have hj_le_k : j ≤ k := Nat.log_mono_right hr_le_m
        have hj_lo_nat : 2 ^ j ≤ r := Nat.pow_log_le_self 2 (by omega)
        have hj_hi_nat : r < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r
        have hj_lo : U₀ * (2 : ℝ) ^ j ≤ |ρ.im| := by
          have h1 : ((2 ^ j : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj_lo_nat
          have h2 : (r : ℝ) ≤ |ρ.im| / U₀ := Nat.floor_le (by positivity)
          rw [Nat.cast_pow, Nat.cast_ofNat] at h1
          exact (le_div_iff₀' hU₀_pos).mp (h1.trans h2)
        have hj_hi : |ρ.im| ≤ 2 * (U₀ * (2 : ℝ) ^ j) := by
          have h1 : |ρ.im| / U₀ < (r : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : r + 1 ≤ 2 ^ (j + 1) := hj_hi_nat
          have h3 : (r : ℝ) + 1 ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h2
          rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ] at h3
          have hlt := (div_lt_iff₀' hU₀_pos).mp (lt_of_lt_of_le h1 h3)
          linarith
        exact Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨hρz, hρσ, hj_lo, hj_hi⟩
    have hunion_fin : (Z_base ∪ ⋃ j ∈ Finset.range (k + 1), block j).Finite :=
      hZ_base_fin.union ((Finset.range (k + 1)).finite_toSet.biUnion fun j _ => hblock_fin j)
    have hncard_biUnion :
        (⋃ j ∈ Finset.range (k + 1), block j).ncard ≤
          ∑ j ∈ Finset.range (k + 1), (block j).ncard := by
      let K_n : ℕ := k + 1
      change (⋃ j ∈ Finset.range K_n, block j).ncard ≤ ∑ j ∈ Finset.range K_n, (block j).ncard
      induction K_n with
      | zero => simp
      | succ n ih =>
        have hunion_step :
            (⋃ j ∈ Finset.range (n + 1), block j) =
              (⋃ j ∈ Finset.range n, block j) ∪ block n := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
          constructor
          · rintro ⟨j, hj, hxj⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact Or.inl ⟨j, hlt, hxj⟩
            · exact Or.inr hxj
          · rintro (⟨j, hlt, hxj⟩ | hxn)
            · exact ⟨j, Nat.lt_succ_of_lt hlt, hxj⟩
            · exact ⟨n, Nat.lt_succ_self n, hxn⟩
        rw [hunion_step, Finset.sum_range_succ]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right ih _)
    have htot_le : (Z_tot.ncard : ℝ) ≤
        C_base + ∑ j ∈ Finset.range (k + 1), ((block j).ncard : ℝ) := by
      have h1 : Z_tot.ncard ≤ Z_base.ncard + ∑ j ∈ Finset.range (k + 1), (block j).ncard :=
        (Set.ncard_le_ncard hcov_dyad hunion_fin).trans
          ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hncard_biUnion _))
      have h2 : (Z_tot.ncard : ℝ) ≤
          (Z_base.ncard : ℝ) + ∑ j ∈ Finset.range (k + 1), ((block j).ncard : ℝ) := by
        exact_mod_cast h1
      dsimp [C_base]
      linarith
    have hblock_bound : ∀ j ∈ Finset.range (k + 1),
        ((block j).ncard : ℝ) ≤ (2 ^ 43 : ℝ) * T ^ (4 * (1 - σ)) * (Real.log T) ^ 13 := by
      intro j hj
      have hj_le_k : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let Uj : ℝ := U₀ * (2 : ℝ) ^ j
      have hUj_ge : U₀ ≤ Uj := by
        dsimp [Uj]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith only [hU₀_pos, h1]
      have hUj_le_T : Uj ≤ T := by
        have h1 : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hj_le_k
        have h2 : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
        have h3 : ((2 ^ j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans h1 h2)
        have h4 : (m : ℝ) ≤ T / U₀ := Nat.floor_le (by positivity)
        rw [Nat.cast_pow, Nat.cast_ofNat] at h3
        exact (le_div_iff₀' hU₀_pos).mp (h3.trans h4)
      have hUj_pos : 0 < Uj := lt_of_lt_of_le hU₀_pos hUj_ge
      have hdyad := carlson_dyadic_abs_box hσ_lo hσ_hi hUj_ge
      have hpow_mono : Uj ^ (4 * (1 - σ)) ≤ T ^ (4 * (1 - σ)) :=
        Real.rpow_le_rpow hUj_pos.le hUj_le_T (by linarith)
      have hUj1 : 1 ≤ Uj := le_trans (Real.one_le_exp (by norm_num)) hUj_ge
      have hlog_mono : (Real.log Uj) ^ 13 ≤ (Real.log T) ^ 13 :=
        pow_le_pow_left₀ (Real.log_nonneg hUj1) (Real.log_le_log hUj_pos hUj_le_T) 13
      exact hdyad.trans
        (mul_le_mul
          (mul_le_mul_of_nonneg_left hpow_mono (by norm_num))
          hlog_mono
          (pow_nonneg (Real.log_nonneg hUj1) 13)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hT_pos.le _)))
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 4 * Real.log T := by
      have h2k_le : (2 : ℝ) ^ k ≤ T := by
        have h1 : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
        have h2 : ((2 ^ k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
        have h3 : (m : ℝ) ≤ T / U₀ := Nat.floor_le (by positivity)
        have hU₀1 : 1 ≤ U₀ := Real.one_le_exp (by norm_num)
        have h4 : T / U₀ ≤ T := div_le_self hT_pos.le hU₀1
        rw [Nat.cast_pow, Nat.cast_ofNat] at h2
        exact h2.trans (h3.trans h4)
      have hl := Real.log_le_log (by positivity) h2k_le
      rw [Real.log_pow] at hl
      have hk_log : (k : ℝ) * (1 / 2 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left half_le_log_two_local (Nat.cast_nonneg k)
      push_cast
      linarith
    have hsum_blocks :
        (∑ j ∈ Finset.range (k + 1), ((block j).ncard : ℝ)) ≤
          (2 ^ 45 : ℝ) * T ^ (4 * (1 - σ)) * (Real.log T) ^ 14 := by
      calc (∑ j ∈ Finset.range (k + 1), ((block j).ncard : ℝ))
          ≤ ∑ _j ∈ Finset.range (k + 1),
              ((2 ^ 43 : ℝ) * T ^ (4 * (1 - σ)) * (Real.log T) ^ 13) :=
            Finset.sum_le_sum hblock_bound
        _ = ((k + 1 : ℕ) : ℝ) * ((2 ^ 43 : ℝ) * T ^ (4 * (1 - σ)) * (Real.log T) ^ 13) := by
            simp
        _ ≤ (4 * Real.log T) * ((2 ^ 43 : ℝ) * T ^ (4 * (1 - σ)) * (Real.log T) ^ 13) :=
            mul_le_mul_of_nonneg_right hk1_le (by positivity)
        _ = (2 ^ 45 : ℝ) * T ^ (4 * (1 - σ)) * (Real.log T) ^ 14 := by ring
    have hbase_term : C_base ≤ C_base * T ^ (4 * (1 - σ)) * (Real.log T) ^ 14 := by
      calc C_base = C_base * 1 * 1 := by ring
        _ ≤ C_base * T ^ (4 * (1 - σ)) * (Real.log T) ^ 14 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpowT_ge1 hC_base_pos.le)
              hlog_pow_ge1 zero_le_one (by positivity)
    calc ((Z_tot.ncard : ℕ) : ℝ)
        ≤ C_base + ∑ j ∈ Finset.range (k + 1), ((block j).ncard : ℝ) := htot_le
      _ ≤ C_base * T ^ (4 * (1 - σ)) * (Real.log T) ^ 14 +
            (2 ^ 45 : ℝ) * T ^ (4 * (1 - σ)) * (Real.log T) ^ 14 :=
          add_le_add hbase_term hsum_blocks
      _ = (C_base + (2 ^ 45 : ℝ)) * T ^ (4 * (1 - σ)) * (Real.log T) ^ 14 := by ring

end Erdos381
