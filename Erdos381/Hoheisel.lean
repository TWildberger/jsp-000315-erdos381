module

public import Erdos381.LowerBound
public import Erdos381.UpperBound
public import Erdos381.HoheiselZFR
public import Erdos381.HoheiselZeroDensity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Hoheisel's (1930) Short-Interval Prime Theorem and Unconditional Resolution of Erdős #381

This final module proves Hoheisel's short-interval prime theorem unconditionally
(`hoheisel_short_interval_primes : ShortIntervalPrimeHypothesis`) by combining:

1. **Rectangle Boundary Calculus & `dslope` Simple-Pole Extraction (`boxBoundaryIntegral`):**
   Pure Fundamental-Theorem-of-Calculus evaluation of `∮ dz / (z - w)` around axis-aligned boxes
   via `Complex.log` on `slitPlane` (`Complex.log (-z)` on the left edge) together with `dslope`
   residue extraction for entire numerators.
2. **Elementary Cubic B-Spline Mellin Kernel (`E_η`, `K_y`, `bSpline4`):**
   Entire fourth-difference exponential kernel `K_y u₀ η s = exp (u₀ * s) * (E_η η s) ^ 4` whose
   vertical line integral on `Re(s) = σ₁ > 0` evaluates cleanly by contour shifting and 4-fold
   `dslope` expansion of `exp` to the compactly supported nonnegative cubic B-spline `bSpline4`.
3. **Subdivided Finite-Box `dslope` Factorization of `riemannZeta₁`:**
   Zero-meromorphic-library extraction of the pole at `s = 1` and zeros `ρ` of `riemannZeta` in
   `[σ_half, σ₁] × [-T₁, T₁]`, paired with Littlewood's zero-free region (`HoheiselZFR`) and
   Carlson's $L^2$ zero-density estimate (`HoheiselZeroDensity`).
4. **Unconditional Discharge of `JSP-000315` & Erdős Problem #381:**
   `erdos_pointwise_next_hcn_gap`, `erdos_1944_lower_bound`, `nicolas_1971_upper_bound`,
   `jsp_000315_highly_composite_growth`, `erdos_381_neg`, and `erdos_381_neg_monic`.
-/

@[expose] public noncomputable section

open Complex Finset Filter MeasureTheory Metric Real Set
open scoped Classical Topology ComplexConjugate Interval ArithmeticFunction.vonMangoldt
  LSeries.notation Chebyshev BigOperators

namespace Erdos381

/-!
## 1. Axis-Aligned Rectangle Boundary Calculus & `dslope` Simple-Pole Extraction
-/

private lemma hasDerivAt_ofReal_complex (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x :=
  (hasDerivAt_id (x : ℂ)).comp_ofReal

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around `[a, b] × [c, d]`. -/
def boxBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
    I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

/-- Predicate for `z : ℂ` lying on one of the four closed edges of `[a, b] × [c, d]`. -/
def memBoxBoundary (a b c d : ℝ) (z : ℂ) : Prop :=
  (z.re ∈ Icc a b ∧ (z.im = c ∨ z.im = d)) ∨
    (z.im ∈ Icc c d ∧ (z.re = a ∨ z.re = b))

/-- Continuity of `f` along each of the four parameterized edges of `[a, b] × [c, d]`. -/
def BoxSegContinuous (f : ℂ → ℂ) (a b c d : ℝ) : Prop :=
  ContinuousOn (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) (Icc a b) ∧
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) (Icc a b) ∧
    ContinuousOn (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) (Icc c d) ∧
    ContinuousOn (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) (Icc c d)

private lemma boxSegContinuous_of_continuousOn {f : ℂ → ℂ} {S : Set ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f S)
    (hsub : ∀ z : ℂ, memBoxBoundary a b c d z → z ∈ S) :
    BoxSegContinuous f a b c d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hf.comp (by fun_prop) fun x hx => hsub _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  · exact hf.comp (by fun_prop) fun x hx => hsub _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  · exact hf.comp (by fun_prop) fun y hy => hsub _ (Or.inr ⟨by simpa using hy, Or.inr (by simp)⟩)
  · exact hf.comp (by fun_prop) fun y hy => hsub _ (Or.inr ⟨by simpa using hy, Or.inl (by simp)⟩)

private lemma boxSegContinuous_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : BoxSegContinuous f a b c d) (hg : BoxSegContinuous g a b c d) :
    BoxSegContinuous (fun z => f z + g z) a b c d :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

private lemma boxSegContinuous_sub {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : BoxSegContinuous f a b c d) (hg : BoxSegContinuous g a b c d) :
    BoxSegContinuous (fun z => f z - g z) a b c d :=
  ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, hf.2.2.1.sub hg.2.2.1, hf.2.2.2.sub hg.2.2.2⟩

private lemma boxSegContinuous_const_mul (α : ℂ) {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : BoxSegContinuous f a b c d) :
    BoxSegContinuous (fun z => α * f z) a b c d :=
  ⟨continuousOn_const.mul hf.1, continuousOn_const.mul hf.2.1,
    continuousOn_const.mul hf.2.2.1, continuousOn_const.mul hf.2.2.2⟩

private lemma boxSegContinuous_list_sum {ι : Type*} (l : List ι) (F : ι → ℂ → ℂ) {a b c d : ℝ}
    (hF : ∀ i ∈ l, BoxSegContinuous (F i) a b c d) :
    BoxSegContinuous (fun z => (l.map (fun i => F i z)).sum) a b c d := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const⟩
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    exact boxSegContinuous_add (hF i List.mem_cons_self)
      (ih fun j hj => hF j (List.mem_cons_of_mem i hj))

private lemma boxBoundaryIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : DifferentiableOn ℂ f (Icc a b ×ℂ Icc c d)) :
    boxBoundaryIntegral f a b c d = 0 := by
  let z₀ : ℂ := (a : ℂ) + (c : ℂ) * I
  let w₀ : ℂ := (b : ℂ) + (d : ℂ) * I
  have hre1 : z₀.re = a := by simp [z₀]
  have hre2 : w₀.re = b := by simp [w₀]
  have him1 : z₀.im = c := by simp [z₀]
  have him2 : w₀.im = d := by simp [w₀]
  have huIcc : [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]] = Icc a b ×ℂ Icc c d := by
    rw [hre1, hre2, him1, him2, Set.uIcc_of_le hab, Set.uIcc_of_le hcd]
  have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z₀ w₀ (by rwa [huIcc])
  simpa [boxBoundaryIntegral, hre1, hre2, him1, him2, smul_eq_mul] using hcg

private lemma boxBoundaryIntegral_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hfg : ∀ z : ℂ, memBoxBoundary a b c d z → f z = g z) :
    boxBoundaryIntegral f a b c d = boxBoundaryIntegral g a b c d := by
  have huab : Set.uIcc a b = Icc a b := Set.uIcc_of_le hab
  have hucd : Set.uIcc c d = Icc c d := Set.uIcc_of_le hcd
  have h1 : (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) =
      ∫ x : ℝ in a..b, g ((x : ℂ) + (c : ℂ) * I) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [huab] at hx; exact hfg _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  have h2 : (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) =
      ∫ x : ℝ in a..b, g ((x : ℂ) + (d : ℂ) * I) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [huab] at hx; exact hfg _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  have h3 : (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in c..d, g ((b : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y hy => by
      rw [hucd] at hy; exact hfg _ (Or.inr ⟨by simpa using hy, Or.inr (by simp)⟩)
  have h4 : (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in c..d, g ((a : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y hy => by
      rw [hucd] at hy; exact hfg _ (Or.inr ⟨by simpa using hy, Or.inl (by simp)⟩)
  unfold boxBoundaryIntegral
  rw [h1, h2, h3, h4]

private lemma boxBoundaryIntegral_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : BoxSegContinuous f a b c d) (hg : BoxSegContinuous g a b c d) :
    boxBoundaryIntegral (fun z => f z + g z) a b c d =
      boxBoundaryIntegral f a b c d + boxBoundaryIntegral g a b c d := by
  have huab : Set.uIcc a b = Icc a b := Set.uIcc_of_le hab
  have hucd : Set.uIcc c d = Icc c d := Set.uIcc_of_le hcd
  have hi1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume a b :=
    (by rw [huab]; exact hf.1 : ContinuousOn _ (Set.uIcc a b)).intervalIntegrable
  have hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (c : ℂ) * I)) volume a b :=
    (by rw [huab]; exact hg.1 : ContinuousOn _ (Set.uIcc a b)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume a b :=
    (by rw [huab]; exact hf.2.1 : ContinuousOn _ (Set.uIcc a b)).intervalIntegrable
  have hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (d : ℂ) * I)) volume a b :=
    (by rw [huab]; exact hg.2.1 : ContinuousOn _ (Set.uIcc a b)).intervalIntegrable
  have hi3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume c d :=
    (by rw [hucd]; exact hf.2.2.1 : ContinuousOn _ (Set.uIcc c d)).intervalIntegrable
  have hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume c d :=
    (by rw [hucd]; exact hg.2.2.1 : ContinuousOn _ (Set.uIcc c d)).intervalIntegrable
  have hi4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume c d :=
    (by rw [hucd]; exact hf.2.2.2 : ContinuousOn _ (Set.uIcc c d)).intervalIntegrable
  have hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume c d :=
    (by rw [hucd]; exact hg.2.2.2 : ContinuousOn _ (Set.uIcc c d)).intervalIntegrable
  unfold boxBoundaryIntegral
  rw [intervalIntegral.integral_add hi1 hg1, intervalIntegral.integral_add hi2 hg2,
    intervalIntegral.integral_add hi3 hg3, intervalIntegral.integral_add hi4 hg4]
  ring

private lemma boxBoundaryIntegral_sub {f g : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : BoxSegContinuous f a b c d) (hg : BoxSegContinuous g a b c d) :
    boxBoundaryIntegral (fun z => f z - g z) a b c d =
      boxBoundaryIntegral f a b c d - boxBoundaryIntegral g a b c d := by
  have hneg : BoxSegContinuous (fun z => -g z) a b c d := by
    simpa using boxSegContinuous_const_mul (-1 : ℂ) hg
  have h1 := boxBoundaryIntegral_add hab hcd hf hneg
  have h2 : boxBoundaryIntegral (fun z => -g z) a b c d = -boxBoundaryIntegral g a b c d := by
    unfold boxBoundaryIntegral
    simp only [intervalIntegral.integral_neg]
    ring
  simpa [sub_eq_add_neg, h2] using h1

private lemma boxBoundaryIntegral_const_mul (α : ℂ) {f : ℂ → ℂ} (a b c d : ℝ) :
    boxBoundaryIntegral (fun z => α * f z) a b c d = α * boxBoundaryIntegral f a b c d := by
  unfold boxBoundaryIntegral
  simp only [intervalIntegral.integral_const_mul]
  ring

private lemma boxBoundaryIntegral_list_sum {ι : Type*} (l : List ι) (F : ι → ℂ → ℂ)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ∀ i ∈ l, BoxSegContinuous (F i) a b c d) :
    boxBoundaryIntegral (fun z => (l.map (fun i => F i z)).sum) a b c d =
      (l.map (fun i => boxBoundaryIntegral (F i) a b c d)).sum := by
  induction l with
  | nil =>
    simp [boxBoundaryIntegral]
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [boxBoundaryIntegral_add hab hcd (hF i List.mem_cons_self)
      (boxSegContinuous_list_sum is F fun j hj => hF j (List.mem_cons_of_mem i hj)),
      ih fun j hj => hF j (List.mem_cons_of_mem i hj)]

/-- If `F : ℂ → ℂ` is a global primitive of `f` on `ℂ \ {0}` and `0` avoids all four lines
`x = a`, `x = b`, `y = c`, `y = d`, then `boxBoundaryIntegral f a b c d = 0` by FTC. -/
private lemma boxBoundaryIntegral_eq_zero_of_hasDerivAt_off_zero {F f : ℂ → ℂ}
    (hF : ∀ z : ℂ, z ≠ 0 → HasDerivAt F (f z) z) (hf_cont : ContinuousOn f {z : ℂ | z ≠ 0})
    {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    boxBoundaryIntegral f a b c d = 0 := by
  have hhor : ∀ y : ℝ, y ≠ 0 →
      (∫ x : ℝ in a..b, f ((x : ℂ) + (y : ℂ) * I)) =
        F ((b : ℂ) + (y : ℂ) * I) - F ((a : ℂ) + (y : ℂ) * I) := by
    intro y hy
    have hne : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro x h; have := congrArg Complex.im h; simp at this; exact hy this
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => F ((t : ℂ) + (y : ℂ) * I)) (f ((x : ℂ) + (y : ℂ) * I)) x := by
      intro x _
      have hγ : HasDerivAt (fun w : ℂ => w + (y : ℂ) * I) (1 : ℂ) (x : ℂ) :=
        (hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * I)
      have hC : HasDerivAt (fun w : ℂ => F (w + (y : ℂ) * I))
          (f ((x : ℂ) + (y : ℂ) * I) * 1) (x : ℂ) :=
        (hF _ (hne x)).comp (x : ℂ) hγ
      rw [mul_one] at hC
      exact hC.comp_ofReal
    have hint : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume a b :=
      (hf_cont.comp (by fun_prop) fun x _ => hne x).intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hvert : ∀ x : ℝ, x ≠ 0 →
      I * (∫ y : ℝ in c..d, f ((x : ℂ) + (y : ℂ) * I)) =
        F ((x : ℂ) + (d : ℂ) * I) - F ((x : ℂ) + (c : ℂ) * I) := by
    intro x hx
    have hne : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro y h; have := congrArg Complex.re h; simp at this; exact hx this
    have hderiv : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun t : ℝ => F ((x : ℂ) + (t : ℂ) * I))
          (I * f ((x : ℂ) + (y : ℂ) * I)) y := by
      intro y _
      have hγ : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (y : ℂ) := by
        convert ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ) using 1
        · ext w; dsimp
        · ring
      have hC : HasDerivAt (fun w : ℂ => F ((x : ℂ) + w * I))
          (f ((x : ℂ) + (y : ℂ) * I) * I) (y : ℂ) :=
        (hF _ (hne y)).comp (y : ℂ) hγ
      rw [mul_comm] at hC
      exact hC.comp_ofReal
    have hint : IntervalIntegrable (fun y : ℝ => I * f ((x : ℂ) + (y : ℂ) * I)) volume c d :=
      (continuousOn_const.mul (hf_cont.comp (by fun_prop) fun y _ => hne y)).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  unfold boxBoundaryIntegral
  rw [hhor c hc, hhor d hd, hvert b hb, hvert a ha]
  ring

/-- Pure-FTC evaluation of `∮ dz / z = 2πi` around `[a, b] × [c, d]` (`a < 0 < b`, `c < 0 < d`),
using `Complex.log z` on the bottom, top, and right edges and `Complex.log (-z)` on the left edge. -/
private lemma boxBoundaryIntegral_inv_zero {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    boxBoundaryIntegral (fun z : ℂ => (1 : ℂ) / z) a b c d = 2 * (Real.pi : ℂ) * I := by
  have hhor : ∀ y : ℝ, y ≠ 0 →
      (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * I)) =
        Complex.log ((b : ℂ) + (y : ℂ) * I) - Complex.log ((a : ℂ) + (y : ℂ) * I) := by
    intro y hy
    have hslit : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) ∈ Complex.slitPlane := by
      intro x; rw [Complex.mem_slitPlane_iff]; right; simpa using hy
    have hne : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) ≠ 0 := fun x => Complex.slitPlane_ne_zero (hslit x)
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => Complex.log ((t : ℂ) + (y : ℂ) * I))
          ((1 : ℂ) / ((x : ℂ) + (y : ℂ) * I)) x := by
      intro x _
      have hγ : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (1 : ℂ) x :=
        (hasDerivAt_ofReal_complex x).add_const ((y : ℂ) * I)
      exact hγ.clog_real (hslit x)
    have hint : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (y : ℂ) * I)) volume a b :=
      (Continuous.div continuous_const (by fun_prop) hne).intervalIntegrable a b
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hright :
      I * (∫ y : ℝ in c..d, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)) =
        Complex.log ((b : ℂ) + (d : ℂ) * I) - Complex.log ((b : ℂ) + (c : ℂ) * I) := by
    have hslit : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I) ∈ Complex.slitPlane := by
      intro y; rw [Complex.mem_slitPlane_iff]; left; simpa using hb
    have hne : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I) ≠ 0 := fun y => Complex.slitPlane_ne_zero (hslit y)
    have hderiv : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun t : ℝ => Complex.log ((b : ℂ) + (t : ℂ) * I))
          (I * ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I))) y := by
      intro y _
      have hγ : HasDerivAt (fun t : ℝ => (b : ℂ) + (t : ℂ) * I) I y := by
        convert ((hasDerivAt_ofReal_complex y).mul_const I).const_add (b : ℂ) using 1
        ring
      convert hγ.clog_real (hslit y) using 1
      ring
    have hint : IntervalIntegrable
        (fun y : ℝ => I * ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I))) volume c d :=
      (continuous_const.mul (Continuous.div continuous_const (by fun_prop) hne)).intervalIntegrable c d
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hleft :
      I * (∫ y : ℝ in c..d, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)) =
        Complex.log (-((a : ℂ) + (d : ℂ) * I)) - Complex.log (-((a : ℂ) + (c : ℂ) * I)) := by
    have hslit : ∀ y : ℝ, (-((a : ℂ) + (y : ℂ) * I)) ∈ Complex.slitPlane := by
      intro y; rw [Complex.mem_slitPlane_iff]; left; simp; linarith
    have hne : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro y h; have := congrArg Complex.re h; simp at this; linarith
    have hderiv : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun t : ℝ => Complex.log (-((a : ℂ) + (t : ℂ) * I)))
          (I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I))) y := by
      intro y _
      have hγ : HasDerivAt (fun t : ℝ => -((a : ℂ) + (t : ℂ) * I)) (-I) y := by
        convert (((hasDerivAt_ofReal_complex y).mul_const I).const_add (a : ℂ)).fun_neg using 1
        ring
      convert hγ.clog_real (hslit y) using 1
      have hz := hne y
      field_simp [hz]
    have hint : IntervalIntegrable
        (fun y : ℝ => I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I))) volume c d :=
      (continuous_const.mul (Continuous.div continuous_const (by fun_prop) hne)).intervalIntegrable c d
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlog_pos : ∀ z : ℂ, 0 < z.im → Complex.log z - Complex.log (-z) = (Real.pi : ℂ) * I := by
    intro z hz
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
    push_cast
    ring
  have hlog_neg : ∀ z : ℂ, z.im < 0 → Complex.log z - Complex.log (-z) = -(Real.pi : ℂ) * I := by
    intro z hz
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]
    push_cast
    ring
  unfold boxBoundaryIntegral
  dsimp only
  rw [hhor c hc.ne, hhor d hd.ne', hright, hleft]
  have hd_diff := hlog_pos ((a : ℂ) + (d : ℂ) * I) (by simpa using hd)
  have hc_diff := hlog_neg ((a : ℂ) + (c : ℂ) * I) (by simpa using hc)
  linear_combination hd_diff - hc_diff

/-- Residue `2πi` of `1 / (z - w)` around `[a, b] × [c, d]` when `w ∈ (a, b) × (c, d)`. -/
private lemma boxBoundaryIntegral_inv_sub_of_mem_Ioo {a b c d : ℝ} {w : ℂ}
    (hw : w ∈ Ioo a b ×ℂ Ioo c d) :
    boxBoundaryIntegral (fun z : ℂ => (1 : ℂ) / (z - w)) a b c d = 2 * (Real.pi : ℂ) * I := by
  obtain ⟨⟨hwa, hwb⟩, ⟨hwc, hwd⟩⟩ := hw
  have hbot : (∫ x : ℝ in a..b, (1 : ℂ) / (((x : ℂ) + (c : ℂ) * I) - w)) =
      ∫ x : ℝ in (a - w.re)..(b - w.re), (1 : ℂ) / ((x : ℂ) + ((c - w.im : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => (1 : ℂ) / ((u : ℂ) + ((c - w.im : ℝ) : ℂ) * I)) w.re]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1
    apply Complex.ext <;> simp
  have htop : (∫ x : ℝ in a..b, (1 : ℂ) / (((x : ℂ) + (d : ℂ) * I) - w)) =
      ∫ x : ℝ in (a - w.re)..(b - w.re), (1 : ℂ) / ((x : ℂ) + ((d - w.im : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => (1 : ℂ) / ((u : ℂ) + ((d - w.im : ℝ) : ℂ) * I)) w.re]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1
    apply Complex.ext <;> simp
  have hright : (∫ y : ℝ in c..d, (1 : ℂ) / (((b : ℂ) + (y : ℂ) * I) - w)) =
      ∫ y : ℝ in (c - w.im)..(d - w.im), (1 : ℂ) / (((b - w.re : ℝ) : ℂ) + (y : ℂ) * I) := by
    rw [← intervalIntegral.integral_comp_sub_right
      (fun v : ℝ => (1 : ℂ) / (((b - w.re : ℝ) : ℂ) + (v : ℂ) * I)) w.im]
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1
    apply Complex.ext <;> simp
  have hleft : (∫ y : ℝ in c..d, (1 : ℂ) / (((a : ℂ) + (y : ℂ) * I) - w)) =
      ∫ y : ℝ in (c - w.im)..(d - w.im), (1 : ℂ) / (((a - w.re : ℝ) : ℂ) + (y : ℂ) * I) := by
    rw [← intervalIntegral.integral_comp_sub_right
      (fun v : ℝ => (1 : ℂ) / (((a - w.re : ℝ) : ℂ) + (v : ℂ) * I)) w.im]
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1
    apply Complex.ext <;> simp
  have hshift : boxBoundaryIntegral (fun z : ℂ => (1 : ℂ) / (z - w)) a b c d =
      boxBoundaryIntegral (fun z : ℂ => (1 : ℂ) / z) (a - w.re) (b - w.re) (c - w.im) (d - w.im) := by
    unfold boxBoundaryIntegral
    rw [hbot, htop, hright, hleft]
  rw [hshift]
  exact boxBoundaryIntegral_inv_zero (by linarith) (by linarith) (by linarith) (by linarith)

/-- Exact Cauchy residue formula via `dslope` for `g z / (z - w)` around `[a, b] × [c, d]` whenever
`g` is entire and `w` avoids the boundary of `[a, b] × [c, d]`. -/
private lemma boxBoundaryIntegral_div_sub_of_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {w : ℂ} (hw : ¬ memBoxBoundary a b c d w) :
    boxBoundaryIntegral (fun z : ℂ => g z / (z - w)) a b c d =
      if w ∈ Ioo a b ×ℂ Ioo c d then 2 * (Real.pi : ℂ) * I * g w else 0 := by
  split_ifs with hwin
  · have hdslope_diff : Differentiable ℂ (dslope g w) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hg.differentiableOn
    have hbd_ne : ∀ z : ℂ, memBoxBoundary a b c d z → z ≠ w := by
      intro z hz hEq
      subst hEq
      exact hw hz
    have hcongr : boxBoundaryIntegral (fun z : ℂ => g z / (z - w)) a b c d =
        boxBoundaryIntegral (fun z : ℂ => dslope g w z + g w * ((1 : ℂ) / (z - w))) a b c d := by
      refine boxBoundaryIntegral_congr hab hcd fun z hz => ?_
      have hne : z - w ≠ 0 := sub_ne_zero.mpr (hbd_ne z hz)
      rw [dslope_of_ne g (hbd_ne z hz), slope_def_field]
      field_simp [hne]
      ring
    have hseg1 : BoxSegContinuous (dslope g w) a b c d :=
      boxSegContinuous_of_continuousOn (S := Set.univ)
        hdslope_diff.continuous.continuousOn fun _ _ => Set.mem_univ _
    have hseg2 : BoxSegContinuous (fun z : ℂ => g w * ((1 : ℂ) / (z - w))) a b c d := by
      refine boxSegContinuous_const_mul (g w) ?_
      refine boxSegContinuous_of_continuousOn (S := {z : ℂ | z ≠ w}) ?_ hbd_ne
      exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        fun z hz => sub_ne_zero.mpr hz
    rw [hcongr, boxBoundaryIntegral_add hab hcd hseg1 hseg2,
      boxBoundaryIntegral_eq_zero_of_differentiableOn hab hcd hdslope_diff.differentiableOn,
      zero_add, boxBoundaryIntegral_const_mul, boxBoundaryIntegral_inv_sub_of_mem_Ioo hwin]
    ring
  · have hnot_Icc : w ∉ Icc a b ×ℂ Icc c d := by
      intro hmem
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hmem
      rcases eq_or_lt_of_le h1 with h1eq | h1lt
      · exact hw (Or.inr ⟨⟨h3, h4⟩, Or.inl h1eq.symm⟩)
      rcases eq_or_lt_of_le h2 with h2eq | h2lt
      · exact hw (Or.inr ⟨⟨h3, h4⟩, Or.inr h2eq⟩)
      rcases eq_or_lt_of_le h3 with h3eq | h3lt
      · exact hw (Or.inl ⟨⟨h1, h2⟩, Or.inl h3eq.symm⟩)
      rcases eq_or_lt_of_le h4 with h4eq | h4lt
      · exact hw (Or.inl ⟨⟨h1, h2⟩, Or.inr h4eq⟩)
      exact hwin ⟨⟨h1lt, h2lt⟩, ⟨h3lt, h4lt⟩⟩
    have hdiff : DifferentiableOn ℂ (fun z : ℂ => g z / (z - w)) (Icc a b ×ℂ Icc c d) := by
      refine hg.differentiableOn.div (differentiableOn_id.sub (differentiableOn_const w)) ?_
      intro z hz hsub
      exact hnot_Icc ((sub_eq_zero.mp hsub) ▸ hz)
    exact boxBoundaryIntegral_eq_zero_of_differentiableOn hab hcd hdiff

/-- Vertical telescoping of `boxBoundaryIntegral` across horizontal strips `[t k, t (k + 1)]`. -/
private lemma sum_boxBoundaryIntegral_strips {f : ℂ → ℂ} {a b : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (t : ℕ → ℝ) (ht_mono : ∀ k < M, t k ≤ t (k + 1))
    (hright_cont : ContinuousOn (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) (Icc (t 0) (t M)))
    (hleft_cont : ContinuousOn (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) (Icc (t 0) (t M))) :
    (∑ k ∈ Finset.range M, boxBoundaryIntegral f a b (t k) (t (k + 1))) =
      boxBoundaryIntegral f a b (t 0) (t M) := by
  have ht_le : ∀ j k : ℕ, j ≤ k → k ≤ M → t j ≤ t k := by
    intro j k hjk hkM
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      exact (ih (Nat.le_add_right j m) (by omega)).trans (ht_mono (j + m) (by omega))
  suffices hsub : ∀ m : ℕ, 1 ≤ m → m ≤ M →
      (∑ k ∈ Finset.range m, boxBoundaryIntegral f a b (t k) (t (k + 1))) =
        boxBoundaryIntegral f a b (t 0) (t m) from hsub M hM le_rfl
  intro m hm1 hmM
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm1
  induction r with
  | zero => simp
  | succ r ih =>
    have hr1 : 1 ≤ 1 + r := by omega
    rw [show 1 + (r + 1) = (1 + r) + 1 by omega, Finset.sum_range_succ, ih hr1 (by omega)]
    set K := 1 + r
    have h0K : t 0 ≤ t K := ht_le 0 K (Nat.zero_le K) (by omega)
    have hK1 : t K ≤ t (K + 1) := ht_mono K (by omega)
    have hK1M : t (K + 1) ≤ t M := ht_le (K + 1) M (by omega) le_rfl
    have hsub1 : Set.uIcc (t 0) (t K) ⊆ Icc (t 0) (t M) := by
      rw [Set.uIcc_of_le h0K]; exact Icc_subset_Icc_right (hK1.trans hK1M)
    have hsub2 : Set.uIcc (t K) (t (K + 1)) ⊆ Icc (t 0) (t M) := by
      rw [Set.uIcc_of_le hK1]; exact Icc_subset_Icc h0K hK1M
    have hr_int1 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (t 0) (t K) :=
      (hright_cont.mono hsub1).intervalIntegrable
    have hr_int2 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (t K) (t (K + 1)) :=
      (hright_cont.mono hsub2).intervalIntegrable
    have hl_int1 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (t 0) (t K) :=
      (hleft_cont.mono hsub1).intervalIntegrable
    have hl_int2 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (t K) (t (K + 1)) :=
      (hleft_cont.mono hsub2).intervalIntegrable
    unfold boxBoundaryIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals hr_int1 hr_int2,
      ← intervalIntegral.integral_add_adjacent_intervals hl_int1 hl_int2]
    ring

/-!
## 2. Elementary Cubic B-Spline Mellin Kernel (`E_η`, `K_y`, `bSpline4`)
-/

/-- Entire exponential-difference kernel `(exp (η * s) - 1) / (η * s)` defined globally via `dslope`. -/
def E_η (η : ℝ) (s : ℂ) : ℂ :=
  dslope (fun z : ℂ => Complex.exp ((η : ℂ) * z)) 0 s / (η : ℂ)

private lemma differentiable_E_η (η : ℝ) : Differentiable ℂ (E_η η) := by
  have hF : Differentiable ℂ (fun z : ℂ => Complex.exp ((η : ℂ) * z)) :=
    (differentiable_id.const_mul (η : ℂ)).cexp
  have hd : Differentiable ℂ (dslope (fun z : ℂ => Complex.exp ((η : ℂ) * z)) 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hF.differentiableOn
  exact hd.div_const (η : ℂ)

private lemma E_η_of_ne_zero {η : ℝ} {s : ℂ} (hs : s ≠ 0) :
    E_η η s = (Complex.exp ((η : ℂ) * s) - 1) / ((η : ℂ) * s) := by
  unfold E_η
  rw [dslope_of_ne _ hs, slope_def_field, sub_zero, mul_zero, Complex.exp_zero, div_div,
    mul_comm s (η : ℂ)]

private lemma E_η_eq_integral {η : ℝ} (hη : η ≠ 0) (s : ℂ) :
    E_η η s = ∫ t : ℝ in (0 : ℝ)..1, Complex.exp (((η * t : ℝ) : ℂ) * s) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [mul_zero, Complex.exp_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    unfold E_η
    rw [dslope_same]
    have hd : HasDerivAt (fun z : ℂ => Complex.exp ((η : ℂ) * z)) (η : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (η : ℂ)).cexp
    rw [hd.deriv, div_self hηc]
  · rw [E_η_of_ne_zero hs]
    have hmul_ne : (η : ℂ) * s ≠ 0 := mul_ne_zero hηc hs
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * ((η : ℂ) * s)) / ((η : ℂ) * s))
          (Complex.exp (((η * t : ℝ) : ℂ) * s)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * ((η : ℂ) * s)) ((η : ℂ) * s) t := by
        convert (hasDerivAt_ofReal_complex t).mul_const ((η : ℂ) * s) using 1
        ring
      have h3 := h1.cexp.div_const ((η : ℂ) * s)
      convert h3 using 1
      have harg : ((η * t : ℝ) : ℂ) * s = (t : ℂ) * ((η : ℂ) * s) := by push_cast; ring
      rw [harg, mul_div_cancel_right₀ _ hmul_ne]
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (((η * t : ℝ) : ℂ) * s)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [sub_div]

private lemma norm_E_η_le_exp {η : ℝ} (hη : 0 < η) (s : ℂ) :
    ‖E_η η s‖ ≤ Real.exp (η * |s.re|) := by
  rw [E_η_eq_integral hη.ne']
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖Complex.exp (((η * t : ℝ) : ℂ) * s)‖ ≤ Real.exp (η * |s.re|) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : ((((η * t : ℝ) : ℂ) * s)).re = (η * t) * s.re := by simp
    rw [hre]
    calc (η * t) * s.re ≤ |(η * t) * s.re| := le_abs_self _
      _ = (η * t) * |s.re| := by rw [abs_mul, abs_of_nonneg (by nlinarith [ht.1])]
      _ ≤ (η * 1) * |s.re| := mul_le_mul_of_nonneg_right (by nlinarith [ht.2]) (abs_nonneg _)
      _ = η * |s.re| := by ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma norm_E_η_le_two {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    {s : ℂ} (hs : |s.re| ≤ 2) :
    ‖E_η η s‖ ≤ 2 := by
  calc ‖E_η η s‖ ≤ Real.exp (η * |s.re|) := norm_E_η_le_exp hη0 s
    _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s.re])
    _ ≤ 2 := exp_half_le_two

private lemma norm_E_η_le_four_div {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    {s : ℂ} (hs_re : |s.re| ≤ 2) (hs_im : s.im ≠ 0) :
    ‖E_η η s‖ ≤ 4 / (η * |s.im|) := by
  have hs0 : s ≠ 0 := fun h => hs_im (by simp [h])
  have him_pos : 0 < |s.im| := abs_pos.mpr hs_im
  rw [E_η_of_ne_zero hs0, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le]
  have hnum : ‖Complex.exp ((η : ℂ) * s) - 1‖ ≤ 4 := by
    calc ‖Complex.exp ((η : ℂ) * s) - 1‖
        ≤ ‖Complex.exp ((η : ℂ) * s)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = Real.exp (η * s.re) + 1 := by simp [Complex.norm_exp]
      _ ≤ Real.exp (1 / 2 : ℝ) + 1 := by
          gcongr
          have : s.re ≤ |s.re| := le_abs_self s.re
          nlinarith
      _ ≤ 2 + 1 := by linarith [exp_half_le_two]
      _ ≤ 4 := by norm_num
  have hden : η * |s.im| ≤ η * ‖s‖ :=
    mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm s) hη0.le
  exact div_le_div₀ (by norm_num) hnum (by positivity) hden

/-- Fourth-power Mellin smoothing kernel `K_y u₀ η s = exp (u₀ * s) * (E_η η s) ^ 4`. -/
def K_y (u₀ η : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((u₀ : ℂ) * s) * (E_η η s) ^ 4

private lemma differentiable_K_y (u₀ η : ℝ) : Differentiable ℂ (K_y u₀ η) :=
  ((differentiable_id.const_mul (u₀ : ℂ)).cexp).mul ((differentiable_E_η η).pow 4)

private lemma re_K_y_one_ge {u₀ η : ℝ} (hη : 0 < η) :
    Real.exp u₀ ≤ (K_y u₀ η 1).re ∧ (K_y u₀ η 1).im = 0 := by
  have hE1 : E_η η 1 = (((Real.exp η - 1) / η : ℝ) : ℂ) := by
    rw [E_η_of_ne_zero one_ne_zero, mul_one, ← Complex.ofReal_exp]
    push_cast
    rfl
  have hge1 : 1 ≤ (Real.exp η - 1) / η := by
    rw [one_le_div hη]
    linarith [Real.add_one_le_exp η]
  have hK1 : K_y u₀ η 1 = ((Real.exp u₀ * ((Real.exp η - 1) / η) ^ 4 : ℝ) : ℂ) := by
    unfold K_y
    rw [mul_one, hE1, ← Complex.ofReal_exp]
    push_cast
    rfl
  rw [hK1, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hpow : (1 : ℝ) ≤ ((Real.exp η - 1) / η) ^ 4 := one_le_pow₀ hge1
  nlinarith [Real.exp_pos u₀]

private lemma norm_K_y_le_sixteen (u₀ : ℝ) {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    {s : ℂ} (hs : |s.re| ≤ 2) :
    ‖K_y u₀ η s‖ ≤ 16 * Real.exp (u₀ * s.re) := by
  unfold K_y
  rw [norm_mul, Complex.norm_exp, norm_pow]
  have hre : (((u₀ : ℂ) * s)).re = u₀ * s.re := by simp
  rw [hre]
  have hE := pow_le_pow_left₀ (norm_nonneg _) (norm_E_η_le_two hη0 hη4 hs) 4
  nlinarith [Real.exp_pos (u₀ * s.re), show (2 : ℝ) ^ 4 = 16 by norm_num]

private lemma norm_K_y_le_div_fourth (u₀ : ℝ) {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    {s : ℂ} (hs_re : |s.re| ≤ 2) (hs_im : s.im ≠ 0) :
    ‖K_y u₀ η s‖ ≤ 256 * Real.exp (u₀ * s.re) / (η ^ 4 * |s.im| ^ 4) := by
  unfold K_y
  rw [norm_mul, Complex.norm_exp, norm_pow]
  have hre : (((u₀ : ℂ) * s)).re = u₀ * s.re := by simp
  rw [hre]
  have hE := pow_le_pow_left₀ (norm_nonneg _) (norm_E_η_le_four_div hη0 hη4 hs_re hs_im) 4
  have hpow : (4 / (η * |s.im|)) ^ 4 = 256 / (η ^ 4 * |s.im| ^ 4) := by ring
  rw [hpow] at hE
  calc Real.exp (u₀ * s.re) * ‖E_η η s‖ ^ 4
      ≤ Real.exp (u₀ * s.re) * (256 / (η ^ 4 * |s.im| ^ 4)) :=
        mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    _ = 256 * Real.exp (u₀ * s.re) / (η ^ 4 * |s.im| ^ 4) := by ring

/-! ### Four-Fold `dslope` Remainder of `Complex.exp` & Exact Vertical Line Integral -/

private def expD1 : ℂ → ℂ := dslope Complex.exp 0
private def expD2 : ℂ → ℂ := dslope expD1 0
private def expD3 : ℂ → ℂ := dslope expD2 0
private def expD4 : ℂ → ℂ := dslope expD3 0

private lemma differentiable_expD1 : Differentiable ℂ expD1 := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr Complex.differentiable_exp.differentiableOn

private lemma differentiable_expD2 : Differentiable ℂ expD2 := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr differentiable_expD1.differentiableOn

private lemma differentiable_expD3 : Differentiable ℂ expD3 := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr differentiable_expD2.differentiableOn

private lemma differentiable_expD4 : Differentiable ℂ expD4 := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr differentiable_expD3.differentiableOn

private lemma exp_sub_cubic_eq_integral (w : ℂ) :
    Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6) =
      w ^ 4 * ∫ t : ℝ in (0 : ℝ)..1, (((1 - t) ^ 3 / 6 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * w) := by
  let P : ℝ → ℂ := fun t =>
    (1 + ((1 - t : ℝ) : ℂ) * w + (((1 - t : ℝ) : ℂ) * w) ^ 2 / 2 +
      (((1 - t : ℝ) : ℂ) * w) ^ 3 / 6) * Complex.exp ((t : ℂ) * w)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt P (w ^ 4 * ((((1 - t) ^ 3 / 6 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * w))) t := by
    intro t _
    have hu : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t := by
      have h1 : HasDerivAt (fun s : ℝ => (1 : ℂ) - (s : ℂ)) (-(1 : ℂ)) t :=
        (hasDerivAt_ofReal_complex t).const_sub (1 : ℂ)
      convert h1 using 1
      ext s; push_cast; ring
    have huw : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ) * w) (-w) t := by
      convert hu.mul_const w using 1
      ring
    have hpoly : HasDerivAt
        (fun s : ℝ => 1 + ((1 - s : ℝ) : ℂ) * w + (((1 - s : ℝ) : ℂ) * w) ^ 2 / 2 +
          (((1 - s : ℝ) : ℂ) * w) ^ 3 / 6)
        (-w + (2 * (((1 - t : ℝ) : ℂ) * w) ^ 1 * (-w)) / 2 +
          (3 * (((1 - t : ℝ) : ℂ) * w) ^ 2 * (-w)) / 6) t :=
      (((huw.const_add 1).add ((huw.pow 2).div_const 2)).add ((huw.pow 3).div_const 6))
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w))
        (Complex.exp ((t : ℂ) * w) * w) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        convert (hasDerivAt_ofReal_complex t).mul_const w using 1
        ring
      exact h1.cexp
    have hprod := hpoly.mul hexp
    convert hprod using 1
    push_cast
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ => w ^ 4 * ((((1 - t) ^ 3 / 6 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * w)))
      volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [P]
  simp

private lemma mul_pow_four_expD4 (w : ℂ) :
    w ^ 4 * expD4 w = Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6) := by
  have h1_0 : expD1 0 = 1 := by
    simp [expD1, dslope_same]
  have h1_eq : ∀ z : ℂ, z * expD1 z = Complex.exp z - 1 := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [expD1, dslope_of_ne _ hz, slope_def_field, sub_zero, Complex.exp_zero,
        mul_div_cancel₀ _ hz]
  have h2_eq : ∀ z : ℂ, z ^ 2 * expD2 z = Complex.exp z - 1 - z := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [expD2, dslope_of_ne _ hz, slope_def_field, sub_zero, h1_0]
      calc z ^ 2 * ((expD1 z - 1) / z) = z * (z * ((expD1 z - 1) / z)) := by ring
        _ = z * (expD1 z - 1) := by rw [mul_div_cancel₀ _ hz]
        _ = z * expD1 z - z := by ring
        _ = Complex.exp z - 1 - z := by rw [h1_eq]
  have hint_norm : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖∫ t : ℝ in (0 : ℝ)..1, (((1 - t) ^ 3 / 6 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * z)‖ ≤ 3 := by
    intro z hz
    have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(((1 - t) ^ 3 / 6 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * z)‖ ≤ 3 := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have h1mt_nn : 0 ≤ (1 - t) ^ 3 / 6 := div_nonneg (pow_nonneg (by linarith [ht.2]) 3) (by norm_num)
      have h1mt_le : (1 - t) ^ 3 / 6 ≤ 1 := by
        have hp : (1 - t) ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [ht.2]) (by linarith [ht.1]) 3
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1mt_nn, Complex.norm_exp]
      have h2 : (((t : ℂ) * z)).re ≤ 1 := by
        calc (((t : ℂ) * z)).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
          _ = |t| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * 1 := mul_le_mul (by rw [abs_of_nonneg ht.1.le]; exact ht.2) hz (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h3 : Real.exp (((t : ℂ) * z)).re ≤ 3 :=
        (Real.exp_le_exp.mpr h2).trans Real.exp_one_lt_three.le
      nlinarith [Real.exp_pos (((t : ℂ) * z)).re]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb
  let seq : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hseq_ne : ∀ n : ℕ, seq n ≠ 0 := by
    intro n; dsimp [seq]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hseq_le1 : ∀ n : ℕ, ‖seq n‖ ≤ 1 := by
    intro n
    dsimp [seq]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
    have h0 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Complex.ofReal_zero] at h0
    exact h0.congr fun n => rfl
  have hseq_norm_tend : Tendsto (fun n : ℕ => ‖seq n‖) atTop (𝓝 0) := by
    simpa using hseq_tend.norm
  have h2_0 : expD2 0 = 1 / 2 := by
    have ht1 : Tendsto (fun n : ℕ => expD2 (seq n)) atTop (𝓝 (expD2 0)) :=
      (differentiable_expD2.continuous.tendsto 0).comp hseq_tend
    have ht2 : Tendsto (fun n : ℕ => expD2 (seq n)) atTop (𝓝 (1 / 2 : ℂ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa using hseq_norm_tend.const_mul (4 : ℝ))
      have hz := hseq_ne n
      have hid : expD2 (seq n) - 1 / 2 =
          seq n * (1 / 6 + seq n * ∫ t : ℝ in (0 : ℝ)..1,
            (((1 - t) ^ 3 / 6 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * seq n)) := by
        have hm := h2_eq (seq n)
        have hrem := exp_sub_cubic_eq_integral (seq n)
        have hmul : (seq n) ^ 2 * (expD2 (seq n) - 1 / 2) =
            (seq n) ^ 2 * (seq n * (1 / 6 + seq n * ∫ t : ℝ in (0 : ℝ)..1,
              (((1 - t) ^ 3 / 6 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * seq n))) := by
          linear_combination hm + hrem
        exact mul_left_cancel₀ (pow_ne_zero 2 hz) hmul
      rw [hid, norm_mul]
      have hinner : ‖(1 / 6 : ℂ) + seq n * ∫ t : ℝ in (0 : ℝ)..1,
          (((1 - t) ^ 3 / 6 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * seq n)‖ ≤ 4 := by
        calc ‖(1 / 6 : ℂ) + seq n * _‖
            ≤ ‖(1 / 6 : ℂ)‖ + ‖seq n‖ * ‖∫ t : ℝ in (0 : ℝ)..1, _‖ := by
              rw [← norm_mul]; exact norm_add_le _ _
          _ ≤ 1 + 1 * 3 := by
              have h16 : ‖(1 / 6 : ℂ)‖ ≤ 1 := by norm_num
              exact add_le_add h16 (mul_le_mul (hseq_le1 n) (hint_norm _ (hseq_le1 n))
                (norm_nonneg _) zero_le_one)
          _ = 4 := by norm_num
      linarith [mul_le_mul_of_nonneg_left hinner (norm_nonneg (seq n))]
    exact tendsto_nhds_unique ht1 ht2
  have h3_eq : ∀ z : ℂ, z ^ 3 * expD3 z = Complex.exp z - 1 - z - z ^ 2 / 2 := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [expD3, dslope_of_ne _ hz, slope_def_field, sub_zero, h2_0]
      calc z ^ 3 * ((expD2 z - 1 / 2) / z) = z ^ 2 * (z * ((expD2 z - 1 / 2) / z)) := by ring
        _ = z ^ 2 * (expD2 z - 1 / 2) := by rw [mul_div_cancel₀ _ hz]
        _ = z ^ 2 * expD2 z - z ^ 2 / 2 := by ring
        _ = Complex.exp z - 1 - z - z ^ 2 / 2 := by rw [h2_eq]
  have h3_0 : expD3 0 = 1 / 6 := by
    have ht1 : Tendsto (fun n : ℕ => expD3 (seq n)) atTop (𝓝 (expD3 0)) :=
      (differentiable_expD3.continuous.tendsto 0).comp hseq_tend
    have ht2 : Tendsto (fun n : ℕ => expD3 (seq n)) atTop (𝓝 (1 / 6 : ℂ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa using hseq_norm_tend.const_mul (3 : ℝ))
      have hz := hseq_ne n
      have hid : expD3 (seq n) - 1 / 6 =
          seq n * ∫ t : ℝ in (0 : ℝ)..1,
            (((1 - t) ^ 3 / 6 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * seq n) := by
        have hm := h3_eq (seq n)
        have hrem := exp_sub_cubic_eq_integral (seq n)
        have hmul : (seq n) ^ 3 * (expD3 (seq n) - 1 / 6) =
            (seq n) ^ 3 * (seq n * ∫ t : ℝ in (0 : ℝ)..1,
              (((1 - t) ^ 3 / 6 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * seq n)) := by
          linear_combination hm + hrem
        exact mul_left_cancel₀ (pow_ne_zero 3 hz) hmul
      rw [hid, norm_mul]
      linarith [mul_le_mul_of_nonneg_left (hint_norm _ (hseq_le1 n)) (norm_nonneg (seq n))]
    exact tendsto_nhds_unique ht1 ht2
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [expD4, dslope_of_ne _ hw, slope_def_field, sub_zero, h3_0]
    calc w ^ 4 * ((expD3 w - 1 / 6) / w) = w ^ 3 * (w * ((expD3 w - 1 / 6) / w)) := by ring
      _ = w ^ 3 * (expD3 w - 1 / 6) := by rw [mul_div_cancel₀ _ hw]
      _ = w ^ 3 * expD3 w - w ^ 3 / 6 := by ring
      _ = Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6) := by rw [h3_eq]; ring

/-- Exact line-integral limit `∫_{-R}^R exp (a * (σ₁ + i t)) / (σ₁ + i t) ^ 4 dt → 2π * max(a, 0)^3 / 6`
for `σ₁ > 0` and any `a : ℝ`, proved by shifting `[σ₁, R] × [-R, R]` (`a ≤ 0`) or
`[-R, σ₁] × [-R, R]` (`a > 0`) as `R → +∞`. -/
private lemma tendsto_vertical_integral_exp_div_pow_four {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (a : ℝ) :
    Tendsto
      (fun R : ℝ =>
        ∫ t : ℝ in (-R)..R,
          Complex.exp ((a : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) / ((σ₁ : ℂ) + (t : ℂ) * I) ^ 4)
      atTop (𝓝 (((2 * Real.pi * (max a 0 ^ 3 / 6) : ℝ) : ℂ))) := by
  let f : ℂ → ℂ := fun z => Complex.exp ((a : ℂ) * z) / z ^ 4
  have htend_inv3 : Tendsto (fun R : ℝ => R ^ (-3 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_right ha]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
      Complex.ofReal_zero]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using htend_inv3.const_mul (4 : ℝ))
    filter_upwards [eventually_ge_atTop (σ₁ + 1)] with R hR
    have hR_pos : 0 < R := by linarith
    have hσR : σ₁ ≤ R := by linarith
    have hmRR : -R ≤ R := by linarith
    have hdiff : DifferentiableOn ℂ f (Icc σ₁ R ×ℂ Icc (-R) R) := by
      refine ((differentiable_id.const_mul (a : ℂ)).cexp.differentiableOn).div
        (differentiableOn_id.pow 4) fun z hz => pow_ne_zero 4 ?_
      intro hz0
      have hre : z.re = 0 := by simp [hz0]
      linarith [hz.1.1, hre]
    have hbox0 := boxBoundaryIntegral_eq_zero_of_differentiableOn hσR hmRR hdiff
    unfold boxBoundaryIntegral at hbox0
    have hlhs : ∫ t : ℝ in (-R)..R, f ((σ₁ : ℂ) + (t : ℂ) * I) =
        (-I) * ((∫ x : ℝ in σ₁..R, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in σ₁..R, f ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, f ((R : ℂ) + (y : ℂ) * I))) := by
      have h1 : I * ∫ y : ℝ in (-R)..R, f ((σ₁ : ℂ) + (y : ℂ) * I) =
          (∫ x : ℝ in σ₁..R, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in σ₁..R, f ((x : ℂ) + (R : ℂ) * I)) +
            I * (∫ y : ℝ in (-R)..R, f ((R : ℂ) + (y : ℂ) * I)) := by
        linear_combination -hbox0
      calc ∫ t : ℝ in (-R)..R, f ((σ₁ : ℂ) + (t : ℂ) * I)
          = (-I) * (I * ∫ y : ℝ in (-R)..R, f ((σ₁ : ℂ) + (y : ℂ) * I)) := by
            rw [← mul_assoc]; simp
        _ = _ := by rw [h1]
    have hf_le : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → ‖f z‖ ≤ 1 / R ^ 4 := by
      intro z hz_re hz_norm
      dsimp [f]
      rw [norm_div, Complex.norm_exp, norm_pow]
      have hre : (((a : ℂ) * z)).re = a * z.re := by simp
      have hexp : Real.exp (((a : ℂ) * z)).re ≤ 1 := by
        rw [hre]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha hz_re)
      have hpow : R ^ 4 ≤ ‖z‖ ^ 4 := pow_le_pow_left₀ hR_pos.le hz_norm 4
      exact div_le_div₀ zero_le_one hexp (by positivity) hpow
    have hbot : ‖∫ x : ℝ in σ₁..R, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ R ^ (-3 : ℝ) := by
      have hb : ∀ x ∈ Set.uIoc σ₁ R, ‖f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ 1 / R ^ 4 := by
        intro x hx
        rw [Set.uIoc_of_le hσR] at hx
        refine hf_le _ (by simp; linarith [hx.1]) ?_
        calc R = |(-R)| := by rw [abs_neg, abs_of_pos hR_pos]
          _ = |(((x : ℂ) + ((-R : ℝ) : ℂ) * I)).im| := by simp
          _ ≤ ‖(x : ℂ) + ((-R : ℝ) : ℂ) * I‖ := Complex.abs_im_le_norm _
      calc ‖∫ x : ℝ in σ₁..R, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖
          ≤ (1 / R ^ 4) * |R - σ₁| := intervalIntegral.norm_integral_le_of_norm_le_const hb
        _ ≤ (1 / R ^ 4) * R := by
            rw [abs_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = R ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hR_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            field_simp [hR_pos.ne']
    have htop : ‖∫ x : ℝ in σ₁..R, f ((x : ℂ) + (R : ℂ) * I)‖ ≤ R ^ (-3 : ℝ) := by
      have hb : ∀ x ∈ Set.uIoc σ₁ R, ‖f ((x : ℂ) + (R : ℂ) * I)‖ ≤ 1 / R ^ 4 := by
        intro x hx
        rw [Set.uIoc_of_le hσR] at hx
        refine hf_le _ (by simp; linarith [hx.1]) ?_
        calc R = |R| := (abs_of_pos hR_pos).symm
          _ = |(((x : ℂ) + (R : ℂ) * I)).im| := by simp
          _ ≤ ‖(x : ℂ) + (R : ℂ) * I‖ := Complex.abs_im_le_norm _
      calc ‖∫ x : ℝ in σ₁..R, f ((x : ℂ) + (R : ℂ) * I)‖
          ≤ (1 / R ^ 4) * |R - σ₁| := intervalIntegral.norm_integral_le_of_norm_le_const hb
        _ ≤ (1 / R ^ 4) * R := by
            rw [abs_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = R ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hR_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            field_simp [hR_pos.ne']
    have hright : ‖∫ y : ℝ in (-R)..R, f ((R : ℂ) + (y : ℂ) * I)‖ ≤ 2 * R ^ (-3 : ℝ) := by
      have hb : ∀ y ∈ Set.uIoc (-R) R, ‖f ((R : ℂ) + (y : ℂ) * I)‖ ≤ 1 / R ^ 4 := by
        intro y _
        refine hf_le _ (by simp [hR_pos.le]) ?_
        calc R = |R| := (abs_of_pos hR_pos).symm
          _ = |(((R : ℂ) + (y : ℂ) * I)).re| := by simp
          _ ≤ ‖(R : ℂ) + (y : ℂ) * I‖ := Complex.abs_re_le_norm _
      calc ‖∫ y : ℝ in (-R)..R, f ((R : ℂ) + (y : ℂ) * I)‖
          ≤ (1 / R ^ 4) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hb
        _ = (1 / R ^ 4) * (2 * R) := by rw [show R - (-R) = 2 * R by ring, abs_of_pos (by positivity)]
        _ = 2 * R ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hR_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            field_simp [hR_pos.ne']
    rw [sub_zero]
    have hlhs' : (∫ t : ℝ in (-R)..R,
        Complex.exp ((a : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) / ((σ₁ : ℂ) + (t : ℂ) * I) ^ 4) =
        (-I) * ((∫ x : ℝ in σ₁..R, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in σ₁..R, f ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, f ((R : ℂ) + (y : ℂ) * I))) := hlhs
    rw [hlhs', norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hsum_le :
        ‖(∫ x : ℝ in σ₁..R, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in σ₁..R, f ((x : ℂ) + (R : ℂ) * I)) +
            I * (∫ y : ℝ in (-R)..R, f ((R : ℂ) + (y : ℂ) * I))‖ ≤
          4 * R ^ (-3 : ℝ) := by
      calc ‖(∫ x : ℝ in σ₁..R, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in σ₁..R, f ((x : ℂ) + (R : ℂ) * I)) +
              I * (∫ y : ℝ in (-R)..R, f ((R : ℂ) + (y : ℂ) * I))‖
          ≤ ‖(∫ x : ℝ in σ₁..R, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in σ₁..R, f ((x : ℂ) + (R : ℂ) * I))‖ +
              ‖I * (∫ y : ℝ in (-R)..R, f ((R : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
        _ ≤ (‖∫ x : ℝ in σ₁..R, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
              ‖∫ x : ℝ in σ₁..R, f ((x : ℂ) + (R : ℂ) * I)‖) +
              ‖∫ y : ℝ in (-R)..R, f ((R : ℂ) + (y : ℂ) * I)‖ := by
            gcongr
            · exact norm_sub_le _ _
            · rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ (R ^ (-3 : ℝ) + R ^ (-3 : ℝ)) + 2 * R ^ (-3 : ℝ) :=
            add_le_add (add_le_add hbot htop) hright
        _ = 4 * R ^ (-3 : ℝ) := by ring
    exact hsum_le
  · rw [max_eq_left ha.le]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using htend_inv3.const_mul (4 * Real.exp (a * σ₁) + 2))
    filter_upwards [eventually_ge_atTop (σ₁ + 1)] with R hR
    have hR_pos : 0 < R := by linarith
    have hmRσ : -R ≤ σ₁ := by linarith
    have hmRR : -R ≤ R := by linarith
    let g_rem : ℂ → ℂ := fun z => (a : ℂ) ^ 4 * expD4 ((a : ℂ) * z)
    let p_neg : ℂ → ℂ := fun z => (1 : ℂ) / z ^ 4 + (a : ℂ) / z ^ 3 + ((a : ℂ) ^ 2 / 2) / z ^ 2
    let p_res : ℂ → ℂ := fun z => ((a : ℂ) ^ 3 / 6) * ((1 : ℂ) / z)
    have hbd_ne0 : ∀ z : ℂ, memBoxBoundary (-R) σ₁ (-R) R z → z ≠ 0 := by
      intro z hz hEq
      rw [hEq] at hz
      rcases hz with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> simp at h <;> linarith
    have hf_decomp : ∀ z : ℂ, memBoxBoundary (-R) σ₁ (-R) R z →
        f z = (g_rem z + p_neg z) + p_res z := by
      intro z hz
      have hz0 := hbd_ne0 z hz
      have h4 := mul_pow_four_expD4 ((a : ℂ) * z)
      dsimp [f, g_rem, p_neg, p_res]
      have hexp_eq : Complex.exp ((a : ℂ) * z) =
          ((a : ℂ) * z) ^ 4 * expD4 ((a : ℂ) * z) +
            (1 + (a : ℂ) * z + ((a : ℂ) * z) ^ 2 / 2 + ((a : ℂ) * z) ^ 3 / 6) := by
        linear_combination -h4
      rw [hexp_eq]
      field_simp [hz0]
      ring
    have hg_diff : Differentiable ℂ g_rem :=
      (differentiable_expD4.comp (differentiable_id.const_mul (a : ℂ))).const_mul ((a : ℂ) ^ 4)
    have hP_neg : ∀ z : ℂ, z ≠ 0 →
        HasDerivAt (fun w : ℂ => -(1 : ℂ) / (3 * w ^ 3) - (a : ℂ) / (2 * w ^ 2) - ((a : ℂ) ^ 2 / 2) / w)
          (p_neg z) z := by
      intro z hz
      have h1 : HasDerivAt (fun w : ℂ => -(1 : ℂ) / (3 * w ^ 3)) ((1 : ℂ) / z ^ 4) z := by
        have hd := ((hasDerivAt_pow 3 z).const_mul (3 : ℂ))
        have hq := (hasDerivAt_const z (-1 : ℂ)).div hd (mul_ne_zero (by norm_num) (pow_ne_zero 3 hz))
        convert hq using 1
        field_simp [hz]; ring
      have h2 : HasDerivAt (fun w : ℂ => (a : ℂ) / (2 * w ^ 2)) (-(a : ℂ) / z ^ 3) z := by
        have hd := ((hasDerivAt_pow 2 z).const_mul (2 : ℂ))
        have hq := (hasDerivAt_const z (a : ℂ)).div hd (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz))
        convert hq using 1
        field_simp [hz]; ring
      have h3 : HasDerivAt (fun w : ℂ => ((a : ℂ) ^ 2 / 2) * w⁻¹) (-(((a : ℂ) ^ 2 / 2) / z ^ 2)) z := by
        have hq := (hasDerivAt_inv hz).const_mul ((a : ℂ) ^ 2 / 2)
        convert hq using 1
        field_simp [hz]
      have h3' : HasDerivAt (fun w : ℂ => ((a : ℂ) ^ 2 / 2) / w) (-(((a : ℂ) ^ 2 / 2) / z ^ 2)) z := by
        simpa only [div_eq_mul_inv] using h3
      convert (h1.sub h2).sub h3' using 1
      dsimp [p_neg]
      ring
    have hp_neg_cont : ContinuousOn p_neg {z : ℂ | z ≠ 0} := by
      dsimp [p_neg]
      refine ((continuousOn_const.div (continuousOn_id.pow 4) fun z hz => pow_ne_zero 4 hz).add
        (continuousOn_const.div (continuousOn_id.pow 3) fun z hz => pow_ne_zero 3 hz)).add
        (continuousOn_const.div (continuousOn_id.pow 2) fun z hz => pow_ne_zero 2 hz)
    have hseg_g : BoxSegContinuous g_rem (-R) σ₁ (-R) R :=
      boxSegContinuous_of_continuousOn (S := Set.univ)
        hg_diff.continuous.continuousOn fun _ _ => Set.mem_univ _
    have hseg_pneg : BoxSegContinuous p_neg (-R) σ₁ (-R) R :=
      boxSegContinuous_of_continuousOn hp_neg_cont hbd_ne0
    have hseg_pres : BoxSegContinuous p_res (-R) σ₁ (-R) R :=
      boxSegContinuous_const_mul ((a : ℂ) ^ 3 / 6)
        (boxSegContinuous_of_continuousOn (S := {z : ℂ | z ≠ 0})
          (continuousOn_const.div continuousOn_id fun z hz => hz) hbd_ne0)
    have hbox_val : boxBoundaryIntegral f (-R) σ₁ (-R) R =
        I * (((2 * Real.pi * (a ^ 3 / 6) : ℝ) : ℂ)) := by
      rw [boxBoundaryIntegral_congr hmRσ hmRR hf_decomp,
        boxBoundaryIntegral_add hmRσ hmRR (boxSegContinuous_add hseg_g hseg_pneg) hseg_pres,
        boxBoundaryIntegral_add hmRσ hmRR hseg_g hseg_pneg,
        boxBoundaryIntegral_eq_zero_of_differentiableOn hmRσ hmRR hg_diff.differentiableOn,
        boxBoundaryIntegral_eq_zero_of_hasDerivAt_off_zero hP_neg hp_neg_cont
          (by linarith) hσ₁.ne' (by linarith) hR_pos.ne',
        boxBoundaryIntegral_const_mul,
        boxBoundaryIntegral_inv_zero (by linarith) hσ₁ (by linarith) hR_pos]
      push_cast
      ring
    unfold boxBoundaryIntegral at hbox_val
    have hdiff_eq :
        (∫ t : ℝ in (-R)..R, f ((σ₁ : ℂ) + (t : ℂ) * I)) -
          (((2 * Real.pi * (a ^ 3 / 6) : ℝ) : ℂ)) =
        (-I) * (-(∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          (∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, f (((-R : ℝ) : ℂ) + (y : ℂ) * I))) := by
      have h1 : I * ((∫ y : ℝ in (-R)..R, f ((σ₁ : ℂ) + (y : ℂ) * I)) -
            (((2 * Real.pi * (a ^ 3 / 6) : ℝ) : ℂ))) =
          -(∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
            (∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + (R : ℂ) * I)) +
            I * (∫ y : ℝ in (-R)..R, f (((-R : ℝ) : ℂ) + (y : ℂ) * I)) := by
        linear_combination hbox_val
      calc (∫ t : ℝ in (-R)..R, f ((σ₁ : ℂ) + (t : ℂ) * I)) -
            (((2 * Real.pi * (a ^ 3 / 6) : ℝ) : ℂ))
          = (-I) * (I * ((∫ y : ℝ in (-R)..R, f ((σ₁ : ℂ) + (y : ℂ) * I)) -
              (((2 * Real.pi * (a ^ 3 / 6) : ℝ) : ℂ)))) := by
            rw [← mul_assoc]; simp
        _ = _ := by rw [h1]
    have hbot : ‖∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤
        2 * Real.exp (a * σ₁) * R ^ (-3 : ℝ) := by
      have hb : ∀ x ∈ Set.uIoc (-R) σ₁,
          ‖f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ Real.exp (a * σ₁) / R ^ 4 := by
        intro x hx
        rw [Set.uIoc_of_le hmRσ] at hx
        dsimp [f]
        rw [norm_div, Complex.norm_exp, norm_pow]
        have hre : (((a : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I))).re = a * x := by simp
        have hexp : Real.exp (((a : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I))).re ≤ Real.exp (a * σ₁) := by
          rw [hre]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 ha.le)
        have hzn : R ≤ ‖(x : ℂ) + ((-R : ℝ) : ℂ) * I‖ := by
          calc R = |(-R)| := by rw [abs_neg, abs_of_pos hR_pos]
            _ = |(((x : ℂ) + ((-R : ℝ) : ℂ) * I)).im| := by simp
            _ ≤ ‖(x : ℂ) + ((-R : ℝ) : ℂ) * I‖ := Complex.abs_im_le_norm _
        exact div_le_div₀ (Real.exp_pos _).le hexp (by positivity)
          (pow_le_pow_left₀ hR_pos.le hzn 4)
      calc ‖∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖
          ≤ (Real.exp (a * σ₁) / R ^ 4) * |σ₁ - (-R)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hb
        _ ≤ (Real.exp (a * σ₁) / R ^ 4) * (2 * R) := by
            rw [abs_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * Real.exp (a * σ₁) * R ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hR_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            field_simp [hR_pos.ne']
    have htop : ‖∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + (R : ℂ) * I)‖ ≤
        2 * Real.exp (a * σ₁) * R ^ (-3 : ℝ) := by
      have hb : ∀ x ∈ Set.uIoc (-R) σ₁,
          ‖f ((x : ℂ) + (R : ℂ) * I)‖ ≤ Real.exp (a * σ₁) / R ^ 4 := by
        intro x hx
        rw [Set.uIoc_of_le hmRσ] at hx
        dsimp [f]
        rw [norm_div, Complex.norm_exp, norm_pow]
        have hre : (((a : ℂ) * ((x : ℂ) + (R : ℂ) * I))).re = a * x := by simp
        have hexp : Real.exp (((a : ℂ) * ((x : ℂ) + (R : ℂ) * I))).re ≤ Real.exp (a * σ₁) := by
          rw [hre]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 ha.le)
        have hzn : R ≤ ‖(x : ℂ) + (R : ℂ) * I‖ := by
          calc R = |R| := (abs_of_pos hR_pos).symm
            _ = |(((x : ℂ) + (R : ℂ) * I)).im| := by simp
            _ ≤ ‖(x : ℂ) + (R : ℂ) * I‖ := Complex.abs_im_le_norm _
        exact div_le_div₀ (Real.exp_pos _).le hexp (by positivity)
          (pow_le_pow_left₀ hR_pos.le hzn 4)
      calc ‖∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + (R : ℂ) * I)‖
          ≤ (Real.exp (a * σ₁) / R ^ 4) * |σ₁ - (-R)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hb
        _ ≤ (Real.exp (a * σ₁) / R ^ 4) * (2 * R) := by
            rw [abs_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * Real.exp (a * σ₁) * R ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hR_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            field_simp [hR_pos.ne']
    have hleft : ‖∫ y : ℝ in (-R)..R, f (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 2 * R ^ (-3 : ℝ) := by
      have hb : ∀ y ∈ Set.uIoc (-R) R, ‖f (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 1 / R ^ 4 := by
        intro y _
        dsimp [f]
        rw [norm_div, Complex.norm_exp, norm_pow]
        have hre : (((a : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * I))).re = a * (-R) := by simp
        have hexp : Real.exp (((a : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * I))).re ≤ 1 := by
          rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith)
        have hzn : R ≤ ‖((-R : ℝ) : ℂ) + (y : ℂ) * I‖ := by
          calc R = |(-R)| := by rw [abs_neg, abs_of_pos hR_pos]
            _ = |((((-R : ℝ) : ℂ) + (y : ℂ) * I)).re| := by simp
            _ ≤ ‖((-R : ℝ) : ℂ) + (y : ℂ) * I‖ := Complex.abs_re_le_norm _
        exact div_le_div₀ zero_le_one hexp (by positivity) (pow_le_pow_left₀ hR_pos.le hzn 4)
      calc ‖∫ y : ℝ in (-R)..R, f (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖
          ≤ (1 / R ^ 4) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hb
        _ = (1 / R ^ 4) * (2 * R) := by rw [show R - (-R) = 2 * R by ring, abs_of_pos (by positivity)]
        _ = 2 * R ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hR_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            field_simp [hR_pos.ne']
    have hdiff_eq' :
        (∫ t : ℝ in (-R)..R,
          Complex.exp ((a : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) / ((σ₁ : ℂ) + (t : ℂ) * I) ^ 4) -
          (((2 * Real.pi * (a ^ 3 / 6) : ℝ) : ℂ)) =
        (-I) * (-(∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          (∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, f (((-R : ℝ) : ℂ) + (y : ℂ) * I))) := hdiff_eq
    rw [hdiff_eq', norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc ‖-(∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
            (∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + (R : ℂ) * I)) +
            I * (∫ y : ℝ in (-R)..R, f (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖
        ≤ ‖-(∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
            (∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + (R : ℂ) * I))‖ +
            ‖I * (∫ y : ℝ in (-R)..R, f (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
      _ ≤ (‖∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
            ‖∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + (R : ℂ) * I)‖) +
            ‖∫ y : ℝ in (-R)..R, f (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ := by
          gcongr
          · simpa only [norm_neg] using norm_add_le
              (-(∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)))
              (∫ x : ℝ in (-R)..σ₁, f ((x : ℂ) + (R : ℂ) * I))
          · rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ (2 * Real.exp (a * σ₁) * R ^ (-3 : ℝ) + 2 * Real.exp (a * σ₁) * R ^ (-3 : ℝ)) +
            2 * R ^ (-3 : ℝ) :=
          add_le_add (add_le_add hbot htop) hleft
      _ = (4 * Real.exp (a * σ₁) + 2) * R ^ (-3 : ℝ) := by ring

/-- Cubic B-spline weight supported on `(-4 * η, 0)` obtained by Mellin-inverting `K_y`. -/
def bSpline4 (η w : ℝ) : ℝ :=
  (max w 0 ^ 3 - 4 * max (w + η) 0 ^ 3 + 6 * max (w + 2 * η) 0 ^ 3 -
    4 * max (w + 3 * η) 0 ^ 3 + max (w + 4 * η) 0 ^ 3) / (6 * η ^ 4)

private lemma bSpline4_eq_zero_of_le {η w : ℝ} (hη : 0 < η) (hw : w ≤ -4 * η) :
    bSpline4 η w = 0 := by
  unfold bSpline4
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]
  norm_num

private lemma bSpline4_eq_zero_of_nonneg {η w : ℝ} (hη : 0 < η) (hw : 0 ≤ w) :
    bSpline4 η w = 0 := by
  unfold bSpline4
  rw [max_eq_left hw, max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith), max_eq_left (by linarith)]
  have hnum : w ^ 3 - 4 * (w + η) ^ 3 + 6 * (w + 2 * η) ^ 3 -
      4 * (w + 3 * η) ^ 3 + (w + 4 * η) ^ 3 = 0 := by ring
  rw [hnum, zero_div]

private lemma bSpline4_bounds {η : ℝ} (hη : 0 < η) (w : ℝ) :
    0 ≤ bSpline4 η w ∧ bSpline4 η w ≤ 1 / η := by
  have hden_pos : 0 < 6 * η ^ 4 := by positivity
  suffices hnum :
      0 ≤ max w 0 ^ 3 - 4 * max (w + η) 0 ^ 3 + 6 * max (w + 2 * η) 0 ^ 3 -
            4 * max (w + 3 * η) 0 ^ 3 + max (w + 4 * η) 0 ^ 3 ∧
        max w 0 ^ 3 - 4 * max (w + η) 0 ^ 3 + 6 * max (w + 2 * η) 0 ^ 3 -
            4 * max (w + 3 * η) 0 ^ 3 + max (w + 4 * η) 0 ^ 3 ≤ 6 * η ^ 3 by
    unfold bSpline4
    refine ⟨div_nonneg hnum.1 hden_pos.le, ?_⟩
    calc _ / (6 * η ^ 4) ≤ (6 * η ^ 3) / (6 * η ^ 4) :=
          div_le_div_of_nonneg_right hnum.2 hden_pos.le
      _ = 1 / η := by field_simp [hη.ne']
  by_cases h1 : w ≤ -4 * η
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      sub_self]
    exact ⟨le_rfl, by positivity⟩
  by_cases h2 : w ≤ -3 * η
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_left (by linarith)]
    have hu0 : 0 ≤ w + 4 * η := by linarith
    have hu1 : w + 4 * η ≤ η := by linarith
    have hp : (w + 4 * η) ^ 3 ≤ η ^ 3 := pow_le_pow_left₀ hu0 hu1 3
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
      add_zero, zero_add]
    exact ⟨by positivity, by linarith [show (0 : ℝ) ≤ η ^ 3 by positivity]⟩
  by_cases h3 : w ≤ -2 * η
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    set u : ℝ := w + 3 * η
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ η := by dsimp [u]; linarith
    have hid1 : (0 : ℝ) ^ 3 - 4 * 0 ^ 3 + 6 * 0 ^ 3 - 4 * (w + 3 * η) ^ 3 + (w + 4 * η) ^ 3 =
        η ^ 3 + 3 * η ^ 2 * u + 3 * u ^ 2 * (η - u) := by dsimp [u]; ring
    have hid2 : 4 * η ^ 3 - (η ^ 3 + 3 * η ^ 2 * u + 3 * u ^ 2 * (η - u)) =
        3 * (η - u) ^ 2 * (η + u) := by ring
    rw [hid1]
    have hnn1 : 0 ≤ η ^ 3 + 3 * η ^ 2 * u + 3 * u ^ 2 * (η - u) := by
      have : 0 ≤ η - u := by linarith
      positivity
    have hnn2 : 0 ≤ 3 * (η - u) ^ 2 * (η + u) := by positivity
    exact ⟨hnn1, by linarith [show (0 : ℝ) ≤ η ^ 3 by positivity]⟩
  by_cases h4 : w ≤ -η
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    set u : ℝ := -w - η
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ η := by dsimp [u]; linarith
    have hid1 : (0 : ℝ) ^ 3 - 4 * 0 ^ 3 + 6 * (w + 2 * η) ^ 3 -
        4 * (w + 3 * η) ^ 3 + (w + 4 * η) ^ 3 =
        η ^ 3 + 3 * η ^ 2 * u + 3 * u ^ 2 * (η - u) := by dsimp [u]; ring
    have hid2 : 4 * η ^ 3 - (η ^ 3 + 3 * η ^ 2 * u + 3 * u ^ 2 * (η - u)) =
        3 * (η - u) ^ 2 * (η + u) := by ring
    rw [hid1]
    have hnn1 : 0 ≤ η ^ 3 + 3 * η ^ 2 * u + 3 * u ^ 2 * (η - u) := by
      have : 0 ≤ η - u := by linarith
      positivity
    have hnn2 : 0 ≤ 3 * (η - u) ^ 2 * (η + u) := by positivity
    exact ⟨hnn1, by linarith [show (0 : ℝ) ≤ η ^ 3 by positivity]⟩
  by_cases h5 : w ≤ 0
  · rw [max_eq_right h5, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    have hid : (0 : ℝ) ^ 3 - 4 * (w + η) ^ 3 + 6 * (w + 2 * η) ^ 3 -
        4 * (w + 3 * η) ^ 3 + (w + 4 * η) ^ 3 = (-w) ^ 3 := by ring
    rw [hid]
    have hu0 : 0 ≤ -w := by linarith
    have hu1 : -w ≤ η := by linarith
    have hp : (-w) ^ 3 ≤ η ^ 3 := pow_le_pow_left₀ hu0 hu1 3
    exact ⟨by positivity, by linarith [show (0 : ℝ) ≤ η ^ 3 by positivity]⟩
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    have hid : w ^ 3 - 4 * (w + η) ^ 3 + 6 * (w + 2 * η) ^ 3 -
        4 * (w + 3 * η) ^ 3 + (w + 4 * η) ^ 3 = 0 := by ring
    rw [hid]
    exact ⟨le_rfl, by positivity⟩

/-- Exact Mellin inversion of `K_y u₀ η s * (n : ℂ) ^ (-s)` for every integer `n ≥ 1`. -/
private lemma tendsto_vertical_integral_K_y_mul_nat_cpow
    {σ₁ η : ℝ} (hσ₁ : 0 < σ₁) (hη : 0 < η) (u₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun R : ℝ =>
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ in (-R)..R,
            K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I) * (n : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I)))
      atTop (𝓝 ((bSpline4 η (u₀ - Real.log (n : ℝ)) : ℝ) : ℂ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  set w : ℝ := u₀ - Real.log (n : ℝ)
  let J : ℝ → ℝ → ℂ := fun a R =>
    ∫ t : ℝ in (-R)..R,
      Complex.exp ((a : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) / ((σ₁ : ℂ) + (t : ℂ) * I) ^ 4
  have hcongr : ∀ R : ℝ,
      (∫ t : ℝ in (-R)..R,
        K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I) * (n : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I))) =
      ((1 / η ^ 4 : ℝ) : ℂ) *
        (J w R - 4 * J (w + η) R + 6 * J (w + 2 * η) R - 4 * J (w + 3 * η) R + J (w + 4 * η) R) := by
    intro R
    have hpt : ∀ t : ℝ,
        K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I) * (n : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I)) =
          ((1 / η ^ 4 : ℝ) : ℂ) *
            ((Complex.exp ((w : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) / ((σ₁ : ℂ) + (t : ℂ) * I) ^ 4 -
                4 * (Complex.exp (((w + η : ℝ) : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) /
                  ((σ₁ : ℂ) + (t : ℂ) * I) ^ 4) +
                6 * (Complex.exp (((w + 2 * η : ℝ) : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) /
                  ((σ₁ : ℂ) + (t : ℂ) * I) ^ 4) -
                4 * (Complex.exp (((w + 3 * η : ℝ) : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) /
                  ((σ₁ : ℂ) + (t : ℂ) * I) ^ 4)) +
              Complex.exp (((w + 4 * η : ℝ) : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) /
                ((σ₁ : ℂ) + (t : ℂ) * I) ^ 4) := by
      intro t
      set s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
      have hs0 : s ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [s] at this; linarith
      have hcpow : (n : ℂ) ^ (-s) = Complex.exp (-(((Real.log (n : ℝ) : ℝ) : ℂ) * s)) := by
        rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hn_pos.le]
        congr 1; ring
      unfold K_y
      rw [E_η_of_ne_zero hs0, hcpow, div_pow, mul_pow]
      have hbinom : (Complex.exp ((η : ℂ) * s) - 1) ^ 4 =
          1 - 4 * Complex.exp ((η : ℂ) * s) + 6 * Complex.exp ((2 : ℂ) * (η : ℂ) * s) -
            4 * Complex.exp ((3 : ℂ) * (η : ℂ) * s) + Complex.exp ((4 : ℂ) * (η : ℂ) * s) := by
        have he2 : (Complex.exp ((η : ℂ) * s)) ^ 2 = Complex.exp ((2 : ℂ) * (η : ℂ) * s) := by
          rw [sq, ← Complex.exp_add]; congr 1; ring
        have he3 : (Complex.exp ((η : ℂ) * s)) ^ 3 = Complex.exp ((3 : ℂ) * (η : ℂ) * s) := by
          rw [pow_succ, he2, ← Complex.exp_add]; congr 1; ring
        have he4 : (Complex.exp ((η : ℂ) * s)) ^ 4 = Complex.exp ((4 : ℂ) * (η : ℂ) * s) := by
          rw [pow_succ, he3, ← Complex.exp_add]; congr 1; ring
        linear_combination he4 - 4 * he3 + 6 * he2
      rw [hbinom]
      have hw0 : Complex.exp ((u₀ : ℂ) * s) * Complex.exp (-(((Real.log (n : ℝ) : ℝ) : ℂ) * s)) =
          Complex.exp ((w : ℂ) * s) := by
        rw [← Complex.exp_add]; congr 1; dsimp [w]; push_cast; ring
      have hw1 : Complex.exp ((w : ℂ) * s) * Complex.exp ((η : ℂ) * s) =
          Complex.exp (((w + η : ℝ) : ℂ) * s) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hw2 : Complex.exp ((w : ℂ) * s) * Complex.exp ((2 : ℂ) * (η : ℂ) * s) =
          Complex.exp (((w + 2 * η : ℝ) : ℂ) * s) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hw3 : Complex.exp ((w : ℂ) * s) * Complex.exp ((3 : ℂ) * (η : ℂ) * s) =
          Complex.exp (((w + 3 * η : ℝ) : ℂ) * s) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hw4 : Complex.exp ((w : ℂ) * s) * Complex.exp ((4 : ℂ) * (η : ℂ) * s) =
          Complex.exp (((w + 4 * η : ℝ) : ℂ) * s) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexpand :
          Complex.exp ((u₀ : ℂ) * s) *
            ((1 - 4 * Complex.exp ((η : ℂ) * s) + 6 * Complex.exp ((2 : ℂ) * (η : ℂ) * s) -
              4 * Complex.exp ((3 : ℂ) * (η : ℂ) * s) + Complex.exp ((4 : ℂ) * (η : ℂ) * s)) /
              ((η : ℂ) ^ 4 * s ^ 4)) *
            Complex.exp (-(((Real.log (n : ℝ) : ℝ) : ℂ) * s)) =
          ((Complex.exp ((u₀ : ℂ) * s) * Complex.exp (-(((Real.log (n : ℝ) : ℝ) : ℂ) * s))) * 1 -
              4 * ((Complex.exp ((u₀ : ℂ) * s) * Complex.exp (-(((Real.log (n : ℝ) : ℝ) : ℂ) * s))) *
                Complex.exp ((η : ℂ) * s)) +
              6 * ((Complex.exp ((u₀ : ℂ) * s) * Complex.exp (-(((Real.log (n : ℝ) : ℝ) : ℂ) * s))) *
                Complex.exp ((2 : ℂ) * (η : ℂ) * s)) -
              4 * ((Complex.exp ((u₀ : ℂ) * s) * Complex.exp (-(((Real.log (n : ℝ) : ℝ) : ℂ) * s))) *
                Complex.exp ((3 : ℂ) * (η : ℂ) * s)) +
              (Complex.exp ((u₀ : ℂ) * s) * Complex.exp (-(((Real.log (n : ℝ) : ℝ) : ℂ) * s))) *
                Complex.exp ((4 : ℂ) * (η : ℂ) * s)) /
            ((η : ℂ) ^ 4 * s ^ 4) := by ring
      rw [hexpand, hw0, mul_one, hw1, hw2, hw3, hw4]
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
      field_simp [hη_ne, hs0]
    have hint_a : ∀ a : ℝ, IntervalIntegrable
        (fun t : ℝ => Complex.exp ((a : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) /
          ((σ₁ : ℂ) + (t : ℂ) * I) ^ 4) volume (-R) R := by
      intro a
      refine (Continuous.div (by fun_prop) (by fun_prop) fun t => pow_ne_zero 4 ?_).intervalIntegrable (-R) R
      intro h0
      have := congrArg Complex.re h0; simp at this; linarith
    rw [intervalIntegral.integral_congr fun t _ => hpt t, intervalIntegral.integral_const_mul]
    congr 1
    have hi0 := hint_a w
    have hi1 := (hint_a (w + η)).const_mul (4 : ℂ)
    have hi2 := (hint_a (w + 2 * η)).const_mul (6 : ℂ)
    have hi3 := (hint_a (w + 3 * η)).const_mul (4 : ℂ)
    have hi4 := hint_a (w + 4 * η)
    rw [intervalIntegral.integral_add (((hi0.sub hi1).add hi2).sub hi3) hi4,
      intervalIntegral.integral_sub ((hi0.sub hi1).add hi2) hi3,
      intervalIntegral.integral_add (hi0.sub hi1) hi2,
      intervalIntegral.integral_sub hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  simp_rw [hcongr]
  have ht0 := tendsto_vertical_integral_exp_div_pow_four hσ₁ w
  have ht1 := (tendsto_vertical_integral_exp_div_pow_four hσ₁ (w + η)).const_mul (4 : ℂ)
  have ht2 := (tendsto_vertical_integral_exp_div_pow_four hσ₁ (w + 2 * η)).const_mul (6 : ℂ)
  have ht3 := (tendsto_vertical_integral_exp_div_pow_four hσ₁ (w + 3 * η)).const_mul (4 : ℂ)
  have ht4 := tendsto_vertical_integral_exp_div_pow_four hσ₁ (w + 4 * η)
  have hcomb := ((((ht0.sub ht1).add ht2).sub ht3).add ht4).const_mul
    (((1 / (2 * Real.pi) : ℝ) : ℂ) * ((1 / η ^ 4 : ℝ) : ℂ))
  have hcomb' : Tendsto
      (fun R : ℝ =>
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (((1 / η ^ 4 : ℝ) : ℂ) *
            (J w R - 4 * J (w + η) R + 6 * J (w + 2 * η) R -
              4 * J (w + 3 * η) R + J (w + 4 * η) R)))
      atTop (𝓝 ((bSpline4 η w : ℝ) : ℂ)) := by
    refine (hcomb.congr fun R => by ring).trans_eq ?_
    congr 1
    unfold bSpline4
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast
    field_simp [hpi, hη_ne]
  exact hcomb'

/-!
## 3. Truncated Right-Line Integral `[-T₁, T₁]` vs. Finite Von Mangoldt Sum
-/

private lemma neg_logDeriv_riemannZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = LSeries (↗Λ) s := by
  rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

private lemma norm_LSeries_term_vonMangoldt {σ₁ : ℝ} (_hσ₁ : 1 < σ₁) (t : ℝ) (n : ℕ) :
    ‖LSeries.term (↗Λ) ((σ₁ : ℂ) + (t : ℂ) * I) n‖ = (LSeries.term (↗Λ) (σ₁ : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div]
    have hnum : ‖(↗Λ : ℕ → ℂ) n‖ = Λ n := by
      change ‖((Λ n : ℝ) : ℂ)‖ = Λ n
      rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hden : ‖(n : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I)‖ = (n : ℝ) ^ σ₁ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp
    have hreal : ((↗Λ : ℕ → ℂ) n / (n : ℂ) ^ (σ₁ : ℂ)) =
        (((Λ n / (n : ℝ) ^ σ₁ : ℝ) : ℂ)) := by
      change ((Λ n : ℝ) : ℂ) / ((n : ℝ) : ℂ) ^ (σ₁ : ℂ) = _
      rw [← Complex.ofReal_cpow hn_pos.le]
      push_cast
      rfl
    rw [hnum, hden, hreal, Complex.ofReal_re]

private lemma norm_neg_logDeriv_riemannZeta_le_re {σ₁ : ℝ} (hσ₁ : 1 < σ₁) (t : ℝ) :
    ‖-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ (-logDeriv riemannZeta (σ₁ : ℂ)).re ∧
      0 ≤ (-logDeriv riemannZeta (σ₁ : ℂ)).re := by
  set s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
  have hs : 1 < s.re := by simp [s, hσ₁]
  have hs₀ : 1 < (σ₁ : ℂ).re := by simpa using hσ₁
  have hsum_s : Summable (LSeries.term (↗Λ) s) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hsum_0 : Summable (LSeries.term (↗Λ) (σ₁ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs₀
  have hsum_re : Summable (fun n : ℕ => (LSeries.term (↗Λ) (σ₁ : ℂ) n).re) :=
    (Complex.hasSum_re hsum_0.hasSum).summable
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term (↗Λ) s n‖) :=
    hsum_re.congr fun n => (norm_LSeries_term_vonMangoldt hσ₁ t n).symm
  have hre_eq : (-logDeriv riemannZeta (σ₁ : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (↗Λ) (σ₁ : ℂ) n).re := by
    rw [neg_logDeriv_riemannZeta_eq_LSeries hs₀, LSeries, Complex.re_tsum hsum_0]
  refine ⟨?_, ?_⟩
  · rw [neg_logDeriv_riemannZeta_eq_LSeries hs, LSeries, hre_eq]
    calc ‖∑' n : ℕ, LSeries.term (↗Λ) s n‖
        ≤ ∑' n : ℕ, ‖LSeries.term (↗Λ) s n‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' n : ℕ, (LSeries.term (↗Λ) (σ₁ : ℂ) n).re :=
          tsum_congr (norm_LSeries_term_vonMangoldt hσ₁ t)
  · rw [hre_eq]
    exact tsum_nonneg fun n => by
      rw [← norm_LSeries_term_vonMangoldt hσ₁ 0 n]
      exact norm_nonneg _

private lemma integral_inv_fourth_le {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (∫ t : ℝ in A..B, (1 : ℝ) / t ^ 4) ≤ 1 / (3 * A ^ 3) := by
  have hderiv : ∀ t ∈ Set.uIcc A B,
      HasDerivAt (fun u : ℝ => -(1 : ℝ) / (3 * u ^ 3)) ((1 : ℝ) / t ^ 4) t := by
    intro t ht
    rw [Set.uIcc_of_le hAB] at ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hA ht.1).ne'
    have hd := (hasDerivAt_pow 3 t).const_mul (3 : ℝ)
    have hq := (hasDerivAt_const t (-1 : ℝ)).div hd (mul_ne_zero (by norm_num) (pow_ne_zero 3 ht0))
    convert hq using 1
    field_simp [ht0]; ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 4) volume A B := by
    refine (ContinuousOn.div continuousOn_const (continuousOn_id.pow 4) fun t ht => ?_).intervalIntegrable
    rw [Set.uIcc_of_le hAB] at ht
    exact pow_ne_zero 4 (lt_of_lt_of_le hA ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hB_pos : 0 < B := lt_of_lt_of_le hA hAB
  have hneg : -(1 : ℝ) / (3 * B ^ 3) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have heqA : -(1 : ℝ) / (3 * A ^ 3) = -(1 / (3 * A ^ 3)) := neg_div _ _
  linarith

private lemma integral_norm_K_y_le_uniform (u₀ : ℝ) {σ₁ η R : ℝ}
    (hσ₁_lo : 1 < σ₁) (hσ₁_hi : σ₁ ≤ 2) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hR : 1 ≤ R) :
    (∫ t : ℝ in (-R)..R, ‖K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)‖) ≤
      (32 + 512 / η ^ 4) * Real.exp (u₀ * σ₁) := by
  let g : ℝ → ℝ := fun t => ‖K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)‖
  have hg_cont : Continuous g :=
    ((differentiable_K_y u₀ η).continuous.comp (by fun_prop)).norm
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-R) (-1))
    (hg_cont.intervalIntegrable (μ := volume) (-1) R)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-1) 1)
    (hg_cont.intervalIntegrable (μ := volume) 1 R)
  have hre : ∀ t : ℝ, (((σ₁ : ℂ) + (t : ℂ) * I)).re = σ₁ := fun _ => by simp
  have him : ∀ t : ℝ, (((σ₁ : ℂ) + (t : ℂ) * I)).im = t := fun _ => by simp
  have habs_σ : |σ₁| ≤ 2 := abs_le.mpr ⟨by linarith, hσ₁_hi⟩
  have hmid : (∫ t : ℝ in (-1 : ℝ)..1, g t) ≤ 32 * Real.exp (u₀ * σ₁) := by
    have hmono : ∀ t ∈ Icc (-1 : ℝ) 1, g t ≤ 16 * Real.exp (u₀ * σ₁) := by
      intro t _
      have h1 := norm_K_y_le_sixteen u₀ hη0 hη4 (s := (σ₁ : ℂ) + (t : ℂ) * I) (by rw [hre]; exact habs_σ)
      rwa [hre] at h1
    have hle := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (hg_cont.intervalIntegrable (μ := volume) (-1) 1) (intervalIntegrable_const (μ := volume)) hmono
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hpos_tail : (∫ t : ℝ in (1 : ℝ)..R, g t) ≤ (256 / η ^ 4) * Real.exp (u₀ * σ₁) := by
    have hint_inv : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 4) volume 1 R := by
      refine (ContinuousOn.div continuousOn_const (continuousOn_id.pow 4) fun t ht => ?_).intervalIntegrable
      rw [Set.uIcc_of_le hR] at ht
      exact pow_ne_zero 4 (lt_of_lt_of_le zero_lt_one ht.1).ne'
    have hmono : ∀ t ∈ Icc (1 : ℝ) R,
        g t ≤ ((256 * Real.exp (u₀ * σ₁)) / η ^ 4) * ((1 : ℝ) / t ^ 4) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 := norm_K_y_le_div_fourth u₀ hη0 hη4 (s := (σ₁ : ℂ) + (t : ℂ) * I)
        (by rw [hre]; exact habs_σ) (by rw [him]; exact ht0)
      rw [hre, him, abs_of_pos (by linarith [ht.1])] at h1
      calc g t ≤ 256 * Real.exp (u₀ * σ₁) / (η ^ 4 * t ^ 4) := h1
        _ = ((256 * Real.exp (u₀ * σ₁)) / η ^ 4) * ((1 : ℝ) / t ^ 4) := by ring
    have hle := intervalIntegral.integral_mono_on hR (hg_cont.intervalIntegrable 1 R)
      (hint_inv.const_mul _) hmono
    rw [intervalIntegral.integral_const_mul] at hle
    have hinv_le := (integral_inv_fourth_le zero_lt_one hR).trans (by norm_num : (1 : ℝ) / (3 * 1 ^ 3) ≤ 1)
    calc (∫ t : ℝ in (1 : ℝ)..R, g t)
        ≤ ((256 * Real.exp (u₀ * σ₁)) / η ^ 4) * 1 :=
          hle.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
      _ = (256 / η ^ 4) * Real.exp (u₀ * σ₁) := by ring
  have hneg_tail : (∫ t : ℝ in (-R)..(-1 : ℝ), g t) ≤ (256 / η ^ 4) * Real.exp (u₀ * σ₁) := by
    have hcomp : (∫ t : ℝ in (-R)..(-1 : ℝ), g t) = ∫ t : ℝ in (1 : ℝ)..R, g (-t) := by
      simp
    rw [hcomp]
    have hint_inv : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 4) volume 1 R := by
      refine (ContinuousOn.div continuousOn_const (continuousOn_id.pow 4) fun t ht => ?_).intervalIntegrable
      rw [Set.uIcc_of_le hR] at ht
      exact pow_ne_zero 4 (lt_of_lt_of_le zero_lt_one ht.1).ne'
    have hmono : ∀ t ∈ Icc (1 : ℝ) R,
        g (-t) ≤ ((256 * Real.exp (u₀ * σ₁)) / η ^ 4) * ((1 : ℝ) / t ^ 4) := by
      intro t ht
      have ht0 : -t ≠ 0 := by linarith [ht.1]
      have h1 := norm_K_y_le_div_fourth u₀ hη0 hη4 (s := (σ₁ : ℂ) + ((-t : ℝ) : ℂ) * I)
        (by rw [hre]; exact habs_σ) (by rw [him]; exact ht0)
      rw [hre, him, abs_neg, abs_of_pos (by linarith [ht.1])] at h1
      calc g (-t) ≤ 256 * Real.exp (u₀ * σ₁) / (η ^ 4 * t ^ 4) := h1
        _ = ((256 * Real.exp (u₀ * σ₁)) / η ^ 4) * ((1 : ℝ) / t ^ 4) := by ring
    have hle := intervalIntegral.integral_mono_on hR
      ((hg_cont.comp continuous_neg).intervalIntegrable 1 R)
      (hint_inv.const_mul _) hmono
    rw [intervalIntegral.integral_const_mul] at hle
    have hinv_le := (integral_inv_fourth_le zero_lt_one hR).trans (by norm_num : (1 : ℝ) / (3 * 1 ^ 3) ≤ 1)
    calc (∫ t : ℝ in (1 : ℝ)..R, g (-t))
        ≤ ((256 * Real.exp (u₀ * σ₁)) / η ^ 4) * 1 :=
          hle.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
      _ = (256 / η ^ 4) * Real.exp (u₀ * σ₁) := by ring
  have hrhs : 32 * Real.exp (u₀ * σ₁) + (256 / η ^ 4) * Real.exp (u₀ * σ₁) +
      (256 / η ^ 4) * Real.exp (u₀ * σ₁) = (32 + 512 / η ^ 4) * Real.exp (u₀ * σ₁) := by ring
  change (∫ t : ℝ in (-R)..R, g t) ≤ _
  linarith [hs1, hs2, hmid, hpos_tail, hneg_tail, hrhs]

/-- Continuity of `z ↦ logDeriv riemannZeta z` on any set avoiding `1` and `riemannZetaZeros`. -/
private lemma continuousOn_logDeriv_riemannZeta {S : Set ℂ}
    (h1 : ∀ z ∈ S, z ≠ 1) (hz : ∀ z ∈ S, z ∉ riemannZetaZeros) :
    ContinuousOn (logDeriv riemannZeta) S := by
  have hU_open : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
  have hdiff_zeta : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz_ne =>
    (differentiableAt_riemannZeta hz_ne).differentiableWithinAt
  have hd_zeta : DifferentiableOn ℂ (deriv riemannZeta) {z : ℂ | z ≠ 1} :=
    hdiff_zeta.deriv hU_open
  have heq : logDeriv riemannZeta = fun z => deriv riemannZeta z / riemannZeta z := by
    ext z; rw [logDeriv_apply]
  rw [heq]
  exact (hd_zeta.continuousOn.mono h1).div (hdiff_zeta.continuousOn.mono h1) hz

private lemma continuous_neg_logDeriv_riemannZeta_vertical {σ₁ : ℝ} (hσ₁ : 1 < σ₁) :
    Continuous (fun t : ℝ => -logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) := by
  have hcont_on : ContinuousOn (logDeriv riemannZeta) {z : ℂ | 1 < z.re} :=
    continuousOn_logDeriv_riemannZeta
      (fun z (hz : 1 < z.re) hEq => by rw [hEq] at hz; norm_num at hz)
      (fun z (hz : 1 < z.re) => riemannZeta_ne_zero_of_one_le_re hz.le)
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine Continuous.neg (continuous_iff_continuousAt.mpr fun t => ?_)
  exact (hcont_on.continuousAt (hopen.mem_nhds (by simp [hσ₁]))).comp
    (by fun_prop : Continuous (fun u : ℝ => (σ₁ : ℂ) + (u : ℂ) * I)).continuousAt

/-- Termwise Mellin limit of `(1 / (2π)) * ∫_{-R}^R (-ζ'/ζ)(σ₁ + i t) K_y(σ₁ + i t) dt` to the
finite B-spline prime-power sum `∑_{1 ≤ n ≤ ⌊exp(u₀ + 4η)⌋₊} Λ(n) * bSpline4 η (u₀ - log n)`. -/
private lemma tendsto_right_line_vonMangoldt (u₀ : ℝ) {σ₁ η : ℝ}
    (hσ₁_lo : 1 < σ₁) (hσ₁_hi : σ₁ ≤ 2) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    Tendsto
      (fun R : ℝ =>
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ in (-R)..R,
            (-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) *
              K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I))
      atTop
      (𝓝 (((∑ n ∈ Finset.Ioc 0 ⌊Real.exp (u₀ + 4 * η)⌋₊,
        (Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ)) : ℝ) : ℂ))) := by
  let S_val : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊Real.exp (u₀ + 4 * η)⌋₊,
    (Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ))
  let I_R : ℝ → ℂ := fun R =>
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ in (-R)..R,
        (-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) * K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)
  have hs₀ : 1 < (σ₁ : ℂ).re := by simpa using hσ₁_lo
  let a_re : ℕ → ℝ := fun n => (LSeries.term (↗Λ) (σ₁ : ℂ) n).re
  have ha_summ : Summable a_re :=
    (Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt hs₀).hasSum).summable
  have ha_nn : ∀ n : ℕ, 0 ≤ a_re n := fun n => by
    dsimp [a_re]
    rw [← norm_LSeries_term_vonMangoldt hσ₁_lo 0 n]
    exact norm_nonneg _
  have htail_tend : Tendsto (fun N : ℕ => ∑' k : ℕ, a_re (k + N)) atTop (𝓝 0) := by
    have h1 : ∀ N : ℕ, (∑' k : ℕ, a_re (k + N)) = (∑' n : ℕ, a_re n) - ∑ n ∈ Finset.range N, a_re n := by
      intro N
      have h := ha_summ.sum_add_tsum_nat_add N
      linarith
    simp_rw [h1]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' n : ℕ, a_re n)).sub ha_summ.hasSum.tendsto_sum_nat
  let C_K : ℝ := (32 + 512 / η ^ 4) * Real.exp (u₀ * σ₁) / (2 * Real.pi)
  have hC_K_pos : 0 < C_K := by dsimp [C_K]; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_ev : ∀ᶠ N : ℕ in atTop, (∑' k : ℕ, a_re (k + N)) * C_K < ε / 2 := by
    have hlim : Tendsto (fun N : ℕ => (∑' k : ℕ, a_re (k + N)) * C_K) atTop (𝓝 0) := by
      simpa using htail_tend.mul_const C_K
    exact hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN_ge, hN_tail⟩ :=
    ((eventually_ge_atTop (⌊Real.exp (u₀ + 4 * η)⌋₊ + 1)).and htail_ev).exists
  let I_fin : ℝ → ℂ := fun R =>
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ in (-R)..R,
        (∑ n ∈ Finset.range N, LSeries.term (↗Λ) ((σ₁ : ℂ) + (t : ℂ) * I) n) *
          K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)
  have hterm_cont : ∀ n : ℕ,
      Continuous (fun t : ℝ => LSeries.term (↗Λ) ((σ₁ : ℂ) + (t : ℂ) * I) n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [LSeries.term_zero]; exact continuous_const
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have heq : (fun t : ℝ => LSeries.term (↗Λ) ((σ₁ : ℂ) + (t : ℂ) * I) n) =
          fun t : ℝ => (↗Λ : ℕ → ℂ) n * (n : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I)) := by
        ext t
        rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
      rw [heq]
      refine continuous_const.mul ?_
      have hc : ∀ t : ℝ, (n : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I)) =
          Complex.exp (Complex.log (n : ℂ) * (-((σ₁ : ℂ) + (t : ℂ) * I))) :=
        fun _ => Complex.cpow_def_of_ne_zero hn_ne _
      simp_rw [hc]
      fun_prop
  have hIfin_tend : Tendsto I_fin atTop (𝓝 (S_val : ℂ)) := by
    have hIfin_eq : ∀ R : ℝ,
        I_fin R = ∑ n ∈ Finset.range N,
          if n = 0 then (0 : ℂ)
          else ((Λ n : ℝ) : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t : ℝ in (-R)..R,
              K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I) * (n : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I))) := by
      intro R
      dsimp [I_fin]
      have hsum_int :
          (∫ t : ℝ in (-R)..R,
            (∑ n ∈ Finset.range N, LSeries.term (↗Λ) ((σ₁ : ℂ) + (t : ℂ) * I) n) *
              K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)) =
          ∑ n ∈ Finset.range N,
            ∫ t : ℝ in (-R)..R,
              LSeries.term (↗Λ) ((σ₁ : ℂ) + (t : ℂ) * I) n * K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I) := by
        simp_rw [Finset.sum_mul]
        exact intervalIntegral.integral_finsetSum fun n _ =>
          ((hterm_cont n).mul ((differentiable_K_y u₀ η).continuous.comp (by fun_prop))).intervalIntegrable (-R) R
      rw [hsum_int, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with hn0
      · subst hn0; simp
      · have hcongr : ∀ t : ℝ,
            LSeries.term (↗Λ) ((σ₁ : ℂ) + (t : ℂ) * I) n * K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I) =
              ((Λ n : ℝ) : ℂ) *
                (K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I) * (n : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I))) := by
          intro t
          rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
          change ((Λ n : ℝ) : ℂ) * ((n : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I))⁻¹ * _ = _
          ring
        simp_rw [hcongr, intervalIntegral.integral_const_mul]
        ring
    rw [funext hIfin_eq]
    have hsum_lim :
        (S_val : ℂ) = ∑ n ∈ Finset.range N,
          if n = 0 then (0 : ℂ)
          else (((Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ)) : ℝ) : ℂ) := by
      dsimp [S_val]
      rw [Complex.ofReal_sum]
      have hsub : Finset.Ioc 0 ⌊Real.exp (u₀ + 4 * η)⌋₊ ⊆ Finset.range N := by
        intro n hn
        rw [Finset.mem_Ioc] at hn
        rw [Finset.mem_range]
        omega
      have hcongr_ioc :
          (∑ n ∈ Finset.Ioc 0 ⌊Real.exp (u₀ + 4 * η)⌋₊,
              (((Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ)) : ℝ) : ℂ)) =
            ∑ n ∈ Finset.Ioc 0 ⌊Real.exp (u₀ + 4 * η)⌋₊,
              if n = 0 then (0 : ℂ)
              else (((Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ)) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
        rw [ite_eq_right hn0]
      rw [hcongr_ioc]
      refine Finset.sum_subset hsub fun n _ hn_not => ?_
      split_ifs with hn0
      · rfl
      · rw [Finset.mem_Ioc, not_and_or] at hn_not
        rcases hn_not with hnp | hgt
        · omega
        · push Not at hgt
          have hgt_real : Real.exp (u₀ + 4 * η) < (n : ℝ) :=
            (Nat.lt_floor_add_one (Real.exp (u₀ + 4 * η))).trans_le (by exact_mod_cast hgt)
          have hlog_gt : u₀ + 4 * η < Real.log (n : ℝ) := by
            rw [← Real.log_exp (u₀ + 4 * η)]
            exact Real.log_lt_log (Real.exp_pos _) hgt_real
          rw [bSpline4_eq_zero_of_le hη0 (by linarith), mul_zero, Complex.ofReal_zero]
    rw [hsum_lim]
    refine tendsto_finsetSum _ fun n _ => ?_
    split_ifs with hn0
    · exact tendsto_const_nhds
    · have h1 := (tendsto_vertical_integral_K_y_mul_nat_cpow (by linarith : 0 < σ₁) hη0 u₀
        (Nat.one_le_iff_ne_zero.mpr hn0)).const_mul ((Λ n : ℝ) : ℂ)
      simpa [Complex.ofReal_mul] using h1
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hIfin_tend) (ε / 2) (by positivity)
  refine ⟨max 1 R₀, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left 1 R₀).trans hR
  have hRR₀ : R₀ ≤ R := (le_max_right 1 R₀).trans hR
  have hdist_fin : ‖I_fin R - (S_val : ℂ)‖ < ε / 2 := by
    simpa [Complex.dist_eq] using hR₀ R hRR₀
  have hdiff_IR : ‖I_R R - I_fin R‖ ≤ (∑' k : ℕ, a_re (k + N)) * C_K := by
    have hLD_cont := continuous_neg_logDeriv_riemannZeta_vertical hσ₁_lo
    have hK_cont : Continuous (fun t : ℝ => K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)) :=
      (differentiable_K_y u₀ η).continuous.comp (by fun_prop)
    have hsum_cont : Continuous (fun t : ℝ => ∑ n ∈ Finset.range N, LSeries.term (↗Λ) ((σ₁ : ℂ) + (t : ℂ) * I) n) :=
      continuous_finsetSum _ fun n _ => hterm_cont n
    have hi1 : IntervalIntegrable
        (fun t : ℝ => (-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) * K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I))
        volume (-R) R := (hLD_cont.mul hK_cont).intervalIntegrable (-R) R
    have hi2 : IntervalIntegrable
        (fun t : ℝ => (∑ n ∈ Finset.range N, LSeries.term (↗Λ) ((σ₁ : ℂ) + (t : ℂ) * I) n) *
          K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I))
        volume (-R) R := (hsum_cont.mul hK_cont).intervalIntegrable (-R) R
    have hsub_eq : I_R R - I_fin R =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ in (-R)..R,
            ((-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) -
              ∑ n ∈ Finset.range N, LSeries.term (↗Λ) ((σ₁ : ℂ) + (t : ℂ) * I) n) *
            K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I) := by
      dsimp [I_R, I_fin]
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpt_norm : ∀ t : ℝ,
        ‖((-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) -
            ∑ n ∈ Finset.range N, LSeries.term (↗Λ) ((σ₁ : ℂ) + (t : ℂ) * I) n) *
          K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
        (∑' k : ℕ, a_re (k + N)) * ‖K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)‖ := by
      intro t
      set s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
      have hs : 1 < s.re := by simp [s, hσ₁_lo]
      have hsumm_s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
      have htail_eq : (-logDeriv riemannZeta s) - ∑ n ∈ Finset.range N, LSeries.term (↗Λ) s n =
          ∑' k : ℕ, LSeries.term (↗Λ) s (k + N) := by
        rw [neg_logDeriv_riemannZeta_eq_LSeries hs, LSeries]
        have h := hsumm_s.sum_add_tsum_nat_add N
        linear_combination -h
      rw [norm_mul, htail_eq]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hsumm_shift : Summable (fun k : ℕ => ‖LSeries.term (↗Λ) s (k + N)‖) :=
        ((summable_nat_add_iff N).mpr ha_summ).congr fun k =>
          (norm_LSeries_term_vonMangoldt hσ₁_lo t (k + N)).symm
      calc ‖∑' k : ℕ, LSeries.term (↗Λ) s (k + N)‖
          ≤ ∑' k : ℕ, ‖LSeries.term (↗Λ) s (k + N)‖ := norm_tsum_le_tsum_norm hsumm_shift
        _ = ∑' k : ℕ, a_re (k + N) :=
            tsum_congr fun k => norm_LSeries_term_vonMangoldt hσ₁_lo t (k + N)
    have hmRR : -R ≤ R := by linarith
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ => (∑' k : ℕ, a_re (k + N)) * ‖K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)‖)
        volume (-R) R := (hK_cont.norm.const_mul _).intervalIntegrable (-R) R
    have hint_bound := intervalIntegral.norm_integral_le_of_norm_le hmRR
      (Eventually.of_forall fun t _ => hpt_norm t) hint_rhs
    rw [intervalIntegral.integral_const_mul] at hint_bound
    have hK_unif := integral_norm_K_y_le_uniform u₀ hσ₁_lo hσ₁_hi hη0 hη4 hR1
    have htail_nn : 0 ≤ ∑' k : ℕ, a_re (k + N) := tsum_nonneg fun k => ha_nn (k + N)
    calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ in (-R)..R, _‖
        ≤ (1 / (2 * Real.pi)) * ((∑' k : ℕ, a_re (k + N)) *
            ((32 + 512 / η ^ 4) * Real.exp (u₀ * σ₁))) :=
          mul_le_mul_of_nonneg_left
            (hint_bound.trans (mul_le_mul_of_nonneg_left hK_unif htail_nn)) (by positivity)
      _ = (∑' k : ℕ, a_re (k + N)) * C_K := by dsimp [C_K]; ring
  rw [Complex.dist_eq]
  calc ‖I_R R - (S_val : ℂ)‖
      = ‖(I_R R - I_fin R) + (I_fin R - (S_val : ℂ))‖ := by congr 1; ring
    _ ≤ ‖I_R R - I_fin R‖ + ‖I_fin R - (S_val : ℂ)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hdiff_IR.trans_lt hN_tail) hdist_fin
    _ = ε := add_halves ε

/-- Vertical truncation error bound between the finite B-spline von Mangoldt sum and the `[-T₁, T₁]`
line integral on `Re(s) = σ₁ > 1`. -/
private lemma norm_sum_bSpline4_sub_trunc_right_line_le (u₀ : ℝ) {σ₁ η T₁ : ℝ}
    (hσ₁_lo : 1 < σ₁) (hσ₁_hi : σ₁ ≤ 2) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hT₁ : 0 < T₁) :
    ‖(((∑ n ∈ Finset.Ioc 0 ⌊Real.exp (u₀ + 4 * η)⌋₊,
          (Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ)) : ℝ) : ℂ)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ in (-T₁)..T₁,
            (-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) *
              K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      (256 / (3 * Real.pi)) * (-logDeriv riemannZeta (σ₁ : ℂ)).re *
        Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 3) := by
  let F_t : ℝ → ℂ := fun t =>
    (-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) * K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)
  have hF_cont : Continuous F_t :=
    (continuous_neg_logDeriv_riemannZeta_vertical hσ₁_lo).mul
      ((differentiable_K_y u₀ η).continuous.comp (by fun_prop))
  let I_R : ℝ → ℂ := fun R => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ in (-R)..R, F_t t
  let B_err : ℝ := (256 / (3 * Real.pi)) * (-logDeriv riemannZeta (σ₁ : ℂ)).re *
    Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 3)
  have htend_norm : Tendsto (fun R : ℝ => ‖I_R R - I_R T₁‖) atTop
      (𝓝 ‖(((∑ n ∈ Finset.Ioc 0 ⌊Real.exp (u₀ + 4 * η)⌋₊,
        (Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ)) : ℝ) : ℂ)) - I_R T₁‖) :=
    ((tendsto_right_line_vonMangoldt u₀ hσ₁_lo hσ₁_hi hη0 hη4).sub tendsto_const_nhds).norm
  refine le_of_tendsto htend_norm ?_
  filter_upwards [eventually_ge_atTop T₁] with R hR
  have hLD0_nn : 0 ≤ (-logDeriv riemannZeta (σ₁ : ℂ)).re :=
    (norm_neg_logDeriv_riemannZeta_le_re hσ₁_lo 0).2
  have habs_σ : |σ₁| ≤ 2 := abs_le.mpr ⟨by linarith, hσ₁_hi⟩
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (μ := volume) (-R) (-T₁))
    (hF_cont.intervalIntegrable (μ := volume) (-T₁) R)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (μ := volume) (-T₁) T₁)
    (hF_cont.intervalIntegrable (μ := volume) T₁ R)
  have hdiff_int : (∫ t : ℝ in (-R)..R, F_t t) - (∫ t : ℝ in (-T₁)..T₁, F_t t) =
      (∫ t : ℝ in (-R)..(-T₁), F_t t) + (∫ t : ℝ in T₁..R, F_t t) := by
    linear_combination -hs1 - hs2
  let C_num : ℝ := (-logDeriv riemannZeta (σ₁ : ℂ)).re * (256 * Real.exp (u₀ * σ₁) / η ^ 4)
  have hC_num_nn : 0 ≤ C_num := mul_nonneg hLD0_nn (by positivity)
  have hpos_tail : ‖∫ t : ℝ in T₁..R, F_t t‖ ≤ C_num * (1 / (3 * T₁ ^ 3)) := by
    have hint_inv : IntervalIntegrable (fun t : ℝ => C_num * ((1 : ℝ) / t ^ 4)) volume T₁ R := by
      refine ((ContinuousOn.div continuousOn_const (continuousOn_id.pow 4) fun t ht => ?_).const_mul C_num).intervalIntegrable
      rw [Set.uIcc_of_le hR] at ht
      exact pow_ne_zero 4 (lt_of_lt_of_le hT₁ ht.1).ne'
    have hpt : ∀ t ∈ Ioc T₁ R, ‖F_t t‖ ≤ C_num * ((1 : ℝ) / t ^ 4) := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hT₁ ht.1
      dsimp [F_t]
      rw [norm_mul]
      have h1 := (norm_neg_logDeriv_riemannZeta_le_re hσ₁_lo t).1
      have h2 := norm_K_y_le_div_fourth u₀ hη0 hη4 (s := (σ₁ : ℂ) + (t : ℂ) * I)
        (by simpa using habs_σ) (by simpa using ht_pos.ne')
      simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero, sub_self, add_zero,
        add_im, mul_im, mul_one, zero_add, abs_of_pos ht_pos] at h2
      calc ‖-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)‖ *
              ‖K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)‖
          ≤ (-logDeriv riemannZeta (σ₁ : ℂ)).re *
              (256 * Real.exp (u₀ * σ₁) / (η ^ 4 * t ^ 4)) :=
            mul_le_mul h1 h2 (norm_nonneg _) hLD0_nn
        _ = C_num * ((1 : ℝ) / t ^ 4) := by dsimp [C_num]; ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le hR
      (Eventually.of_forall hpt) hint_inv
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (integral_inv_fourth_le hT₁ hR) hC_num_nn)
  have hneg_tail : ‖∫ t : ℝ in (-R)..(-T₁), F_t t‖ ≤ C_num * (1 / (3 * T₁ ^ 3)) := by
    have hcomp : (∫ t : ℝ in (-R)..(-T₁), F_t t) = ∫ t : ℝ in T₁..R, F_t (-t) := by
      simp
    rw [hcomp]
    have hint_inv : IntervalIntegrable (fun t : ℝ => C_num * ((1 : ℝ) / t ^ 4)) volume T₁ R := by
      refine ((ContinuousOn.div continuousOn_const (continuousOn_id.pow 4) fun t ht => ?_).const_mul C_num).intervalIntegrable
      rw [Set.uIcc_of_le hR] at ht
      exact pow_ne_zero 4 (lt_of_lt_of_le hT₁ ht.1).ne'
    have hpt : ∀ t ∈ Ioc T₁ R, ‖F_t (-t)‖ ≤ C_num * ((1 : ℝ) / t ^ 4) := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hT₁ ht.1
      dsimp [F_t]
      rw [norm_mul]
      have h1 := (norm_neg_logDeriv_riemannZeta_le_re hσ₁_lo (-t)).1
      have h2 := norm_K_y_le_div_fourth u₀ hη0 hη4 (s := (σ₁ : ℂ) + ((-t : ℝ) : ℂ) * I)
        (by simpa using habs_σ) (by simp; linarith)
      simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero, sub_self, add_zero,
        add_im, mul_im, mul_one, zero_add, abs_neg, abs_of_pos ht_pos] at h2
      calc ‖-logDeriv riemannZeta ((σ₁ : ℂ) + ((-t : ℝ) : ℂ) * I)‖ *
              ‖K_y u₀ η ((σ₁ : ℂ) + ((-t : ℝ) : ℂ) * I)‖
          ≤ (-logDeriv riemannZeta (σ₁ : ℂ)).re *
              (256 * Real.exp (u₀ * σ₁) / (η ^ 4 * t ^ 4)) :=
            mul_le_mul h1 h2 (norm_nonneg _) hLD0_nn
        _ = C_num * ((1 : ℝ) / t ^ 4) := by dsimp [C_num]; ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le hR
      (Eventually.of_forall hpt) hint_inv
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (integral_inv_fourth_le hT₁ hR) hC_num_nn)
  have hIR_sub : I_R R - I_R T₁ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((∫ t : ℝ in (-R)..(-T₁), F_t t) + (∫ t : ℝ in T₁..R, F_t t)) := by
    dsimp [I_R]
    rw [← mul_sub, hdiff_int]
  rw [hIR_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 / (2 * Real.pi)) * ‖(∫ t : ℝ in (-R)..(-T₁), F_t t) + (∫ t : ℝ in T₁..R, F_t t)‖
      ≤ (1 / (2 * Real.pi)) *
          (C_num * (1 / (3 * T₁ ^ 3)) + C_num * (1 / (3 * T₁ ^ 3))) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hneg_tail hpos_tail))
          (by positivity)
    _ = B_err := by dsimp [C_num, B_err]; ring

/-!
## 4. Entire `dslope` Factorization of `riemannZeta₁` & Subdivided Box Residue Formula
-/

private lemma norm_closedBall_le_of_sphere_le_entire {s₀ : ℂ} {R M : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hf : Differentiable ℂ f) (hM : ∀ z ∈ sphere s₀ R, ‖f z‖ ≤ M) :
    ∀ z ∈ closedBall s₀ R, ‖f z‖ ≤ M := by
  have hd : DiffContOnCl ℂ f (ball s₀ R) := hf.differentiableOn.diffContOnCl
  intro z hz
  rw [← closure_ball s₀ hR.ne'] at hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ hz
  rw [frontier_ball s₀ hR.ne']
  exact hM

private lemma exists_entire_dslope_factorization_aux {s₀ : ℂ} :
    ∀ (fuel : ℕ) {f : ℂ → ℂ} {M : ℝ},
      Differentiable ℂ f →
      f s₀ ≠ 0 →
      (∀ z ∈ sphere s₀ 4, ‖f z‖ ≤ M) →
      M < (5 / 3 : ℝ) ^ fuel * ‖f s₀‖ →
      ∃ (zeros : List ℂ) (g : ℂ → ℂ),
        (∀ ρ ∈ zeros, ρ ∈ closedBall s₀ (3 / 2)) ∧
        Differentiable ℂ g ∧
        (∀ z ∈ closedBall s₀ (3 / 2), g z ≠ 0) ∧
        (5 / 3 : ℝ) ^ zeros.length * ‖f s₀‖ ≤ M ∧
        ∀ z : ℂ, f z = g z * (zeros.map (fun ρ => z - ρ)).prod := by
  intro fuel
  induction fuel with
  | zero =>
    intro f M hf _ hM hfuel
    have hs₀ : ‖f s₀‖ ≤ M :=
      norm_closedBall_le_of_sphere_le_entire (by norm_num) hf hM s₀ (mem_closedBall_self (by norm_num))
    rw [pow_zero, one_mul] at hfuel
    linarith
  | succ fuel ih =>
    intro f M hf hfs₀ hM hfuel
    by_cases hzero : ∃ ρ ∈ closedBall s₀ (3 / 2), f ρ = 0
    · obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hzero
      let f₁ : ℂ → ℂ := dslope f ρ
      have hf₁_diff : Differentiable ℂ f₁ := by
        rw [← differentiableOn_univ]
        exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
      have hf₁_eq : ∀ z : ℂ, f z = (z - ρ) * f₁ z := by
        intro z
        rcases eq_or_ne z ρ with rfl | hne
        · simp [hρ_zero]
        · dsimp [f₁]
          rw [dslope_of_ne f hne, slope_def_field, hρ_zero, sub_zero,
            mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
      have hρ_le : ‖ρ - s₀‖ ≤ 3 / 2 := mem_closedBall_iff_norm.mp hρ_mem
      have hf₁_sphere : ∀ z ∈ sphere s₀ 4, ‖f₁ z‖ ≤ (2 / 5 : ℝ) * M := by
        intro z hz
        have hzn : ‖z - s₀‖ = 4 := mem_sphere_iff_norm.mp hz
        have hdist : (5 / 2 : ℝ) ≤ ‖z - ρ‖ := by
          calc (5 / 2 : ℝ) = 4 - 3 / 2 := by norm_num
            _ ≤ ‖z - s₀‖ - ‖ρ - s₀‖ := by linarith
            _ ≤ ‖(z - s₀) - (ρ - s₀)‖ := norm_sub_norm_le _ _
            _ = ‖z - ρ‖ := by congr 1; ring
        have hmul : ‖z - ρ‖ * ‖f₁ z‖ ≤ M := by
          rw [← norm_mul, ← hf₁_eq z]
          exact hM z hz
        have hle := mul_le_mul_of_nonneg_right hdist (norm_nonneg (f₁ z))
        linarith
      have hf₁_center : (2 / 3 : ℝ) * ‖f s₀‖ ≤ ‖f₁ s₀‖ := by
        have hmul : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖f₁ s₀‖ := by rw [hf₁_eq s₀, norm_mul]
        have hsρ : ‖s₀ - ρ‖ ≤ 3 / 2 := by rwa [norm_sub_rev]
        have hle := mul_le_mul_of_nonneg_right hsρ (norm_nonneg (f₁ s₀))
        linarith
      have hfs₀_pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs₀
      have hf₁_ne : f₁ s₀ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hfuel₁ : (2 / 5 : ℝ) * M < (5 / 3 : ℝ) ^ fuel * ‖f₁ s₀‖ := by
        have h1 : (2 / 5 : ℝ) * M < (2 / 5 : ℝ) * ((5 / 3 : ℝ) ^ (fuel + 1) * ‖f s₀‖) :=
          mul_lt_mul_of_pos_left hfuel (by norm_num)
        have h2 : (2 / 5 : ℝ) * ((5 / 3 : ℝ) ^ (fuel + 1) * ‖f s₀‖) =
            (5 / 3 : ℝ) ^ fuel * ((2 / 3 : ℝ) * ‖f s₀‖) := by rw [pow_succ]; ring
        have h3 : (5 / 3 : ℝ) ^ fuel * ((2 / 3 : ℝ) * ‖f s₀‖) ≤
            (5 / 3 : ℝ) ^ fuel * ‖f₁ s₀‖ :=
          mul_le_mul_of_nonneg_left hf₁_center (by positivity)
        linarith
      obtain ⟨zeros', g, hmem', hg_diff, hg_ne, hpow', hfac'⟩ :=
        ih hf₁_diff hf₁_ne hf₁_sphere hfuel₁
      refine ⟨ρ :: zeros', g, ?_, hg_diff, hg_ne, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hρ_mem
        · exact hmem' w hw'
      · simp only [List.length_cons, pow_succ]
        have h1 : (5 / 3 : ℝ) ^ zeros'.length * ((2 / 3 : ℝ) * ‖f s₀‖) ≤ (2 / 5 : ℝ) * M :=
          (mul_le_mul_of_nonneg_left hf₁_center (by positivity)).trans hpow'
        linarith
      · intro z
        rw [hf₁_eq z, hfac' z]
        simp only [List.map_cons, List.prod_cons]
        ring
    · have hno : ∀ z ∈ closedBall s₀ (3 / 2), f z ≠ 0 :=
        fun z hz hfz => hzero ⟨z, hz, hfz⟩
      have hs₀_le : ‖f s₀‖ ≤ M :=
        norm_closedBall_le_of_sphere_le_entire (by norm_num) hf hM s₀ (mem_closedBall_self (by norm_num))
      refine ⟨[], f, by simp, hf, hno, by simpa using hs₀_le, fun z => by simp⟩

/-- Global entire `dslope` factorization `f z = g z * ∏ ρ ← zeros, (z - ρ)` extracting all zeros of
an entire function `f` inside `closedBall s₀ (3 / 2)` from a sphere bound on `sphere s₀ 4`. -/
private lemma exists_entire_dslope_factorization {s₀ : ℂ} {M : ℝ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hfs₀ : f s₀ ≠ 0) (hM : ∀ z ∈ sphere s₀ 4, ‖f z‖ ≤ M) :
    ∃ (zeros : List ℂ) (g : ℂ → ℂ),
      (∀ ρ ∈ zeros, ρ ∈ closedBall s₀ (3 / 2)) ∧
      Differentiable ℂ g ∧
      (∀ z ∈ closedBall s₀ (3 / 2), g z ≠ 0) ∧
      (zeros.length : ℝ) ≤ (5 / 2 : ℝ) * Real.log (M / ‖f s₀‖) ∧
      ∀ z : ℂ, f z = g z * (zeros.map (fun ρ => z - ρ)).prod := by
  have hfs₀_pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs₀
  have hbern : ∀ n : ℕ, 1 + (2 / 3 : ℝ) * (n : ℝ) ≤ (5 / 3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let fuel : ℕ := ⌊(3 / 2 : ℝ) * (M / ‖f s₀‖)⌋₊ + 1
  have hfuel : M < (5 / 3 : ℝ) ^ fuel * ‖f s₀‖ := by
    have h1 : (3 / 2 : ℝ) * (M / ‖f s₀‖) < (fuel : ℝ) := by
      simpa [fuel] using Nat.lt_floor_add_one ((3 / 2 : ℝ) * (M / ‖f s₀‖))
    have h2 : M / ‖f s₀‖ < 1 + (2 / 3 : ℝ) * (fuel : ℝ) := by linarith
    exact (div_lt_iff₀ hfs₀_pos).mp (h2.trans_le (hbern fuel))
  obtain ⟨zeros, g, hmem, hg_diff, hg_ne, hpow, hfac⟩ :=
    exists_entire_dslope_factorization_aux fuel hf hfs₀ hM hfuel
  have hlog53 : (2 / 5 : ℝ) ≤ Real.log (5 / 3 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 5)
    have h2 : Real.log (3 / 5 : ℝ) = -Real.log (5 / 3 : ℝ) := by
      rw [show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hlen : (zeros.length : ℝ) ≤ (5 / 2 : ℝ) * Real.log (M / ‖f s₀‖) := by
    have hdiv : (5 / 3 : ℝ) ^ zeros.length ≤ M / ‖f s₀‖ := (le_div_iff₀ hfs₀_pos).mpr hpow
    have hl := Real.log_le_log (by positivity) hdiv
    rw [Real.log_pow] at hl
    have hm := mul_le_mul_of_nonneg_left hlog53 (Nat.cast_nonneg (α := ℝ) zeros.length)
    linarith
  exact ⟨zeros, g, hmem, hg_diff, hg_ne, hlen, hfac⟩

private lemma differentiable_list_prod_sub (zeros : List ℂ) :
    Differentiable ℂ (fun w : ℂ => (zeros.map (fun ρ => w - ρ)).prod) := by
  induction zeros with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact differentiable_const 1
  | cons ρ xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (differentiable_id.sub_const ρ).mul ih

private lemma list_prod_sub_eq_zero_of_mem {zeros : List ℂ} {z : ℂ} (hz : z ∈ zeros) :
    (zeros.map (fun ρ => z - ρ)).prod = 0 := by
  induction zeros with
  | nil => simp at hz
  | cons ρ xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hz with rfl | hmem
    · simp
    · rw [ih hmem, mul_zero]

private lemma logDeriv_mul_list_prod_sub {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (zeros : List ℂ) {z : ℂ}
    (hne : g z * (zeros.map (fun ρ => z - ρ)).prod ≠ 0) :
    logDeriv (fun w : ℂ => g w * (zeros.map (fun ρ => w - ρ)).prod) z =
      logDeriv g z + (zeros.map (fun ρ => (1 : ℂ) / (z - ρ))).sum := by
  induction zeros with
  | nil =>
    simp
  | cons ρ xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at hne ⊢
    let u₁ : ℂ → ℂ := fun w => w - ρ
    let u₂ : ℂ → ℂ := fun w => g w * (xs.map (fun r => w - r)).prod
    have h1_ne : u₁ z ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
    have h2_ne : u₂ z ≠ 0 := by
      dsimp [u₂]; intro h0; apply hne; linear_combination (z - ρ) * h0
    have h1_diff : DifferentiableAt ℂ u₁ z := differentiableAt_id.sub_const ρ
    have h2_diff : DifferentiableAt ℂ u₂ z :=
      (hg.differentiableAt).mul (differentiable_list_prod_sub xs).differentiableAt
    have hfun_eq : (fun w : ℂ => g w * ((w - ρ) * (xs.map (fun r => w - r)).prod)) = u₁ * u₂ := by
      ext w; simp [u₁, u₂, Pi.mul_apply]; ring
    rw [hfun_eq, logDeriv_mul z h1_ne h2_ne h1_diff h2_diff, ih h2_ne]
    have hlin : logDeriv u₁ z = (1 : ℂ) / (z - ρ) := by
      dsimp [u₁]
      rw [logDeriv_apply, ((hasDerivAt_id' z).sub_const ρ).deriv]
    rw [hlin]
    ring

private lemma riemannZeta₁_zero_iff_mem_zeros (s : ℂ) :
    riemannZeta₁ s = 0 ↔ s ∈ riemannZetaZeros := by
  rw [mem_riemannZetaZeros]
  rcases eq_or_ne s 1 with rfl | hs
  · simp [riemannZeta_one_ne_zero]
  · rw [riemannZeta_eq_inv_sub_mul hs, mul_eq_zero, inv_eq_zero, sub_eq_zero]
    simp [hs]

private lemma norm_riemannZeta₁_five_quarters_ge_local (t : ℝ) :
    (1 / 48 : ℝ) ≤ ‖riemannZeta₁ (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  let s₀ : ℂ := ((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I
  have hs₀_re : s₀.re = 5 / 4 := by simp [s₀]
  have hs₀_ne1 : s₀ ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hs₀_re, one_re] at this; norm_num at this
  have hsub_ge : (1 / 4 : ℝ) ≤ ‖s₀ - 1‖ := by
    have hre : |(s₀ - 1).re| = 1 / 4 := by rw [sub_re, hs₀_re, one_re]; norm_num
    rw [← hre]; exact Complex.abs_re_le_norm (s₀ - 1)
  have hzeta_ge : (1 / 12 : ℝ) ≤ ‖riemannZeta s₀‖ := by
    have h := norm_riemannZeta_ge_third_sub_one (s := s₀)
      (by rw [hs₀_re]; norm_num) (by rw [hs₀_re]; norm_num)
    rw [hs₀_re] at h; linarith
  have hsub_ne : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs₀_ne1
  have hZ1 : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by
    rw [riemannZeta_eq_inv_sub_mul hs₀_ne1, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul]
  rw [hZ1, norm_mul]
  calc (1 / 48 : ℝ) = (1 / 4 : ℝ) * (1 / 12 : ℝ) := by norm_num
    _ ≤ ‖s₀ - 1‖ * ‖riemannZeta s₀‖ := mul_le_mul hsub_ge hzeta_ge (by positivity) (norm_nonneg _)

/-- Residue formula on a single small strip `[σ_half, σ₁] × [t_lo, t_hi]` of height `≤ 1` whose
four edges avoid `1` and all zeros of `riemannZeta`. -/
private lemma strip_boxBoundaryIntegral_neg_logDeriv_zeta (u₀ η : ℝ)
    {σ_half σ₁ t_lo t_hi : ℝ}
    (hσ_lo : 1 / 2 ≤ σ_half) (hσ_lt1 : σ_half < 1) (hσ₁_gt1 : 1 < σ₁) (hσ₁_hi : σ₁ ≤ 3 / 2)
    (ht_lt : t_lo < t_hi) (ht_len : t_hi - t_lo ≤ 1)
    (ht_lo_ne0 : t_lo ≠ 0) (ht_hi_ne0 : t_hi ≠ 0)
    (hbd_no_zeros : ∀ z : ℂ, memBoxBoundary σ_half σ₁ t_lo t_hi z → z ∉ riemannZetaZeros) :
    ∃ zeros : List ℂ,
      (∀ ρ ∈ zeros, ρ ∈ riemannZetaZeros) ∧
      (zeros.length : ℝ) ≤ 20 * Real.log (|(t_lo + t_hi) / 2| + 20) ∧
      boxBoundaryIntegral (fun z : ℂ => (-logDeriv riemannZeta z) * K_y u₀ η z)
          σ_half σ₁ t_lo t_hi =
        (if (1 : ℂ) ∈ Ioo σ_half σ₁ ×ℂ Ioo t_lo t_hi then 2 * (Real.pi : ℂ) * I * K_y u₀ η 1 else 0) -
          (zeros.map (fun ρ =>
            if ρ ∈ Ioo σ_half σ₁ ×ℂ Ioo t_lo t_hi then 2 * (Real.pi : ℂ) * I * K_y u₀ η ρ else 0)).sum := by
  have hab : σ_half ≤ σ₁ := le_of_lt (lt_trans hσ_lt1 hσ₁_gt1)
  have hcd : t_lo ≤ t_hi := ht_lt.le
  set t_mid : ℝ := (t_lo + t_hi) / 2
  let s₀ : ℂ := ((5 / 4 : ℝ) : ℂ) + (t_mid : ℂ) * I
  have hs₀_re : s₀.re = 5 / 4 := by simp [s₀]
  have hs₀_im : s₀.im = t_mid := by simp [s₀]
  have hs₀_ge : (1 / 48 : ℝ) ≤ ‖riemannZeta₁ s₀‖ := norm_riemannZeta₁_five_quarters_ge_local t_mid
  have hs₀_ne0 : riemannZeta₁ s₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  let M : ℝ := 5 * (|t_mid| + 16) ^ 5
  have hM_sphere : ∀ z ∈ sphere s₀ 4, ‖riemannZeta₁ z‖ ≤ M := by
    intro z hz
    have hzn : ‖z - s₀‖ = 4 := mem_sphere_iff_norm.mp hz
    have hz_re : |z.re - 5 / 4| ≤ 4 := by
      calc |z.re - 5 / 4| = |(z - s₀).re| := by simp [hs₀_re]
        _ ≤ ‖z - s₀‖ := Complex.abs_re_le_norm _
        _ = 4 := hzn
    have hz_im : |z.im - t_mid| ≤ 4 := by
      calc |z.im - t_mid| = |(z - s₀).im| := by simp [hs₀_im]
        _ ≤ ‖z - s₀‖ := Complex.abs_im_le_norm _
        _ = 4 := hzn
    rw [abs_le] at hz_re
    have hzim_le : |z.im| + 12 ≤ |t_mid| + 16 := by
      have h1 : |z.im| - |t_mid| ≤ |z.im - t_mid| := abs_sub_abs_le_abs_sub z.im t_mid
      linarith
    calc ‖riemannZeta₁ z‖
        ≤ 5 * (|z.im| + 12) ^ 5 := norm_riemannZeta₁_le_poly (by linarith) (by linarith)
      _ ≤ 5 * (|t_mid| + 16) ^ 5 := by gcongr
  obtain ⟨zeros, g, _hmem, hg_diff, hg_ne, hlen_le, hfac⟩ :=
    exists_entire_dslope_factorization differentiable_riemannZeta₁ hs₀_ne0 hM_sphere
  have hzeros_zeta : ∀ ρ ∈ zeros, ρ ∈ riemannZetaZeros := by
    intro ρ hρ
    rw [← riemannZeta₁_zero_iff_mem_zeros, hfac ρ, list_prod_sub_eq_zero_of_mem hρ, mul_zero]
  have hlen_bound : (zeros.length : ℝ) ≤ 20 * Real.log (|t_mid| + 20) := by
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hdiv_pos : 0 < M / ‖riemannZeta₁ s₀‖ := div_pos hM_pos (norm_pos_iff.mpr hs₀_ne0)
    have h20 : (20 : ℝ) ≤ |t_mid| + 20 := by linarith [abs_nonneg t_mid]
    have h240 : (240 : ℝ) ≤ (|t_mid| + 20) ^ 3 :=
      (by norm_num : (240 : ℝ) ≤ 20 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h20 3)
    have hdiv_le : M / ‖riemannZeta₁ s₀‖ ≤ (|t_mid| + 20) ^ 8 := by
      calc M / ‖riemannZeta₁ s₀‖ ≤ M / (1 / 48 : ℝ) :=
            div_le_div_of_nonneg_left hM_pos.le (by norm_num) hs₀_ge
        _ = 240 * (|t_mid| + 16) ^ 5 := by dsimp [M]; ring
        _ ≤ (|t_mid| + 20) ^ 3 * (|t_mid| + 20) ^ 5 :=
            mul_le_mul h240 (pow_le_pow_left₀ (by positivity) (by linarith) 5)
              (by positivity) (by positivity)
        _ = (|t_mid| + 20) ^ 8 := by ring
    have hl := Real.log_le_log hdiv_pos hdiv_le
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  have h1_not_bd : ¬ memBoxBoundary σ_half σ₁ t_lo t_hi (1 : ℂ) := by
    rintro (⟨_, h | h⟩ | ⟨_, h | h⟩) <;> simp at h
    · exact ht_lo_ne0 h.symm
    · exact ht_hi_ne0 h.symm
    · linarith
    · linarith
  have hρ_not_bd : ∀ ρ ∈ zeros, ¬ memBoxBoundary σ_half σ₁ t_lo t_hi ρ :=
    fun ρ hρ hbd => hbd_no_zeros ρ hbd (hzeros_zeta ρ hρ)
  have hK_diff : Differentiable ℂ (K_y u₀ η) := differentiable_K_y u₀ η
  have hfac_fun : riemannZeta₁ = fun w : ℂ => g w * (zeros.map (fun ρ => w - ρ)).prod :=
    funext hfac
  have hpt_bd : ∀ z : ℂ, memBoxBoundary σ_half σ₁ t_lo t_hi z →
      (-logDeriv riemannZeta z) * K_y u₀ η z =
        (K_y u₀ η z / (z - 1) -
          (zeros.map (fun ρ => K_y u₀ η z / (z - ρ))).sum) -
        logDeriv g z * K_y u₀ η z := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => h1_not_bd (h ▸ hz)
    have hzz : riemannZeta z ≠ 0 := hbd_no_zeros z hz
    have hz1_ne : riemannZeta₁ z ≠ 0 := fun h0 =>
      hzz ((riemannZeta₁_zero_iff_mem_zeros z).mp h0)
    have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hld_zeta : logDeriv riemannZeta z = -(z - 1)⁻¹ + logDeriv riemannZeta₁ z := by
      rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1,
        riemannZeta_eq_inv_sub_mul hz1]
      field_simp [inv_ne_zero hsub_ne, hz1_ne]
    have hprod_ne : g z * (zeros.map (fun ρ => z - ρ)).prod ≠ 0 := by rwa [← hfac z]
    have hld_z1 : logDeriv riemannZeta₁ z =
        logDeriv g z + (zeros.map (fun ρ => (1 : ℂ) / (z - ρ))).sum := by
      rw [hfac_fun]
      exact logDeriv_mul_list_prod_sub hg_diff zeros hprod_ne
    have hlist_mul :
        (zeros.map (fun ρ => (1 : ℂ) / (z - ρ))).sum * K_y u₀ η z =
          (zeros.map (fun ρ => K_y u₀ η z / (z - ρ))).sum := by
      clear * -
      induction zeros with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [add_mul, ih, one_div_mul_eq_div]
    rw [hld_zeta, hld_z1]
    have hrew : (-(-(z - 1)⁻¹ + (logDeriv g z + (zeros.map (fun ρ => (1 : ℂ) / (z - ρ))).sum))) *
        K_y u₀ η z =
        K_y u₀ η z / (z - 1) -
          (zeros.map (fun ρ => (1 : ℂ) / (z - ρ))).sum * K_y u₀ η z -
          logDeriv g z * K_y u₀ η z := by
      rw [div_eq_mul_inv]
      ring
    rw [hrew, hlist_mul]
  have hg_ld_diff : DifferentiableOn ℂ (fun z : ℂ => logDeriv g z * K_y u₀ η z)
      (Icc σ_half σ₁ ×ℂ Icc t_lo t_hi) := by
    have hld_entire_open : DifferentiableOn ℂ (fun z : ℂ => deriv g z / g z) (ball s₀ (3 / 2)) :=
      ((hg_diff.differentiableOn (s := ball s₀ (3 / 2))).deriv isOpen_ball).div
        hg_diff.differentiableOn (fun z hz => hg_ne z (ball_subset_closedBall hz))
    have hrect_ball : Icc σ_half σ₁ ×ℂ Icc t_lo t_hi ⊆ ball s₀ (3 / 2) := by
      intro z ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      rw [mem_ball_iff_norm]
      have hsq : ‖z - s₀‖ ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : (z - s₀).re = z.re - 5 / 4 := by simp [hs₀_re]
        have h2 : (z - s₀).im = z.im - t_mid := by simp [hs₀_im]
        rw [h1, h2]
        have hre2 : (z.re - 5 / 4) * (z.re - 5 / 4) ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith
        have him2 : (z.im - t_mid) * (z.im - t_mid) ≤ (1 / 2 : ℝ) ^ 2 := by
          dsimp [t_mid]; nlinarith
        linarith
      nlinarith [norm_nonneg (z - s₀)]
    have heq : (fun z : ℂ => logDeriv g z * K_y u₀ η z) =
        fun z : ℂ => (deriv g z / g z) * K_y u₀ η z := by
      ext z; rw [logDeriv_apply]
    rw [heq]
    exact (hld_entire_open.mono hrect_ball).mul hK_diff.differentiableOn
  have hseg_pole1 : BoxSegContinuous (fun z : ℂ => K_y u₀ η z / (z - 1)) σ_half σ₁ t_lo t_hi :=
    boxSegContinuous_of_continuousOn (S := {z : ℂ | z ≠ 1})
      (hK_diff.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const)
        fun z hz => sub_ne_zero.mpr hz)
      (fun z hz hEq => h1_not_bd (hEq ▸ hz))
  have hseg_zeros : ∀ ρ ∈ zeros,
      BoxSegContinuous (fun z : ℂ => K_y u₀ η z / (z - ρ)) σ_half σ₁ t_lo t_hi := fun ρ hρ =>
    boxSegContinuous_of_continuousOn (S := {z : ℂ | z ≠ ρ})
      (hK_diff.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const)
        fun z hz => sub_ne_zero.mpr hz)
      (fun z hz hEq => hρ_not_bd ρ hρ (hEq ▸ hz))
  have hseg_g : BoxSegContinuous (fun z : ℂ => logDeriv g z * K_y u₀ η z) σ_half σ₁ t_lo t_hi := by
    refine boxSegContinuous_of_continuousOn hg_ld_diff.continuousOn fun z hz => ?_
    rcases hz with ⟨hx, rfl | rfl⟩ | ⟨hy, rfl | rfl⟩
    · exact ⟨hx, ⟨le_rfl, hcd⟩⟩
    · exact ⟨hx, ⟨hcd, le_rfl⟩⟩
    · exact ⟨⟨le_rfl, hab⟩, hy⟩
    · exact ⟨⟨hab, le_rfl⟩, hy⟩
  refine ⟨zeros, hzeros_zeta, hlen_bound, ?_⟩
  rw [boxBoundaryIntegral_congr hab hcd hpt_bd,
    boxBoundaryIntegral_sub hab hcd
      (boxSegContinuous_sub hseg_pole1 (boxSegContinuous_list_sum zeros _ hseg_zeros)) hseg_g,
    boxBoundaryIntegral_eq_zero_of_differentiableOn hab hcd hg_ld_diff, sub_zero,
    boxBoundaryIntegral_sub hab hcd hseg_pole1 (boxSegContinuous_list_sum zeros _ hseg_zeros),
    boxBoundaryIntegral_div_sub_of_entire hK_diff hab hcd h1_not_bd,
    boxBoundaryIntegral_list_sum zeros _ hab hcd hseg_zeros]
  congr 2
  exact List.map_congr_left fun ρ hρ =>
    boxBoundaryIntegral_div_sub_of_entire hK_diff hab hcd (hρ_not_bd ρ hρ)

private lemma sum_ite_strict_strip {M : ℕ} (t : ℕ → ℝ) (ht : ∀ k < M, t k < t (k + 1))
    {y₀ : ℝ} (havoid : ∀ j ≤ M, t j ≠ y₀) (val : ℂ) :
    (∑ k ∈ Finset.range M, if t k < y₀ ∧ y₀ < t (k + 1) then val else 0) =
      if t 0 < y₀ ∧ y₀ < t M then val else 0 := by
  have ht_le : ∀ j k : ℕ, j ≤ k → k ≤ M → t j ≤ t k := by
    intro j k hjk hkM
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (ih (Nat.le_add_right j m) (by omega)).trans (ht (j + m) (by omega)).le
  suffices h : ∀ m ≤ M,
      (∑ k ∈ Finset.range m, if t k < y₀ ∧ y₀ < t (k + 1) then val else 0) =
        if t 0 < y₀ ∧ y₀ < t m then val else 0 from h M le_rfl
  intro m hm
  induction m with
  | zero =>
    have hf : ¬ (t 0 < y₀ ∧ y₀ < t 0) := fun ⟨h1, h2⟩ => lt_irrefl y₀ (lt_trans h2 h1)
    simp [hf]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have h0m : t 0 ≤ t m := ht_le 0 m (Nat.zero_le m) (by omega)
    have hm1 : t m < t (m + 1) := ht m (by omega)
    rcases lt_or_gt_of_ne (havoid m (by omega)) with hgt | hlt
    · have hf1 : ¬ (t 0 < y₀ ∧ y₀ < t m) := fun ⟨_, h⟩ => not_lt_of_gt hgt h
      have ht0_lt : t 0 < y₀ := lt_of_le_of_lt h0m hgt
      by_cases hy1 : y₀ < t (m + 1)
      · have ht1 : t m < y₀ ∧ y₀ < t (m + 1) := ⟨hgt, hy1⟩
        have ht2 : t 0 < y₀ ∧ y₀ < t (m + 1) := ⟨ht0_lt, hy1⟩
        rw [ite_eq_right hf1, ite_eq_left ht1, ite_eq_left ht2, zero_add]
      · have hf2 : ¬ (t m < y₀ ∧ y₀ < t (m + 1)) := fun ⟨_, h⟩ => hy1 h
        have hf3 : ¬ (t 0 < y₀ ∧ y₀ < t (m + 1)) := fun ⟨_, h⟩ => hy1 h
        rw [ite_eq_right hf1, ite_eq_right hf2, ite_eq_right hf3, add_zero]
    · have hf2 : ¬ (t m < y₀ ∧ y₀ < t (m + 1)) := fun ⟨h, _⟩ => not_lt_of_gt hlt h
      have hy1 : y₀ < t (m + 1) := lt_trans hlt hm1
      by_cases hy0 : t 0 < y₀
      · have ht1 : t 0 < y₀ ∧ y₀ < t m := ⟨hy0, hlt⟩
        have ht2 : t 0 < y₀ ∧ y₀ < t (m + 1) := ⟨hy0, hy1⟩
        rw [ite_eq_left ht1, ite_eq_right hf2, ite_eq_left ht2, add_zero]
      · have hf1 : ¬ (t 0 < y₀ ∧ y₀ < t m) := fun ⟨h, _⟩ => hy0 h
        have hf3 : ¬ (t 0 < y₀ ∧ y₀ < t (m + 1)) := fun ⟨h, _⟩ => hy0 h
        rw [ite_eq_right hf1, ite_eq_right hf2, ite_eq_right hf3, add_zero]

private lemma list_map_sum_le_length_mul_toFinset_sum {α : Type*} [DecidableEq α]
    (l : List α) (φ : α → ℝ) (hφ : ∀ x ∈ l, 0 ≤ φ x) :
    (l.map φ).sum ≤ (l.length : ℝ) * ∑ x ∈ l.toFinset, φ x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.toFinset_cons,
      Nat.cast_add, Nat.cast_one]
    have hx_nn : 0 ≤ φ x := hφ x List.mem_cons_self
    have hxs_nn : ∀ y ∈ xs, 0 ≤ φ y := fun y hy => hφ y (List.mem_cons_of_mem x hy)
    have hih := ih hxs_nn
    by_cases hmem : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hmem]
      have hsingle : φ x ≤ ∑ y ∈ xs.toFinset, φ y :=
        Finset.single_le_sum (fun y hy => hxs_nn y (List.mem_toFinset.mp hy)) hmem
      linarith
    · rw [Finset.sum_insert hmem]
      have hsum_nn : 0 ≤ ∑ y ∈ xs.toFinset, φ y :=
        Finset.sum_nonneg fun y hy => hxs_nn y (List.mem_toFinset.mp hy)
      have hlen_nn : (0 : ℝ) ≤ (xs.length : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- Global subdivided finite-box residue & contour-side inequality on `[σ_half, σ₁] × [-T₁, T₁]`. -/
private lemma trunc_right_line_sub_pole_le
    {u₀ η σ_half σ₁ T₁ B_cut B_vert : ℝ}
    (hu₀ : 0 ≤ u₀) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hσ_lo : 1 / 2 ≤ σ_half) (hσ_lt1 : σ_half < 1)
    (hσ₁_gt1 : 1 < σ₁) (hσ₁_hi : σ₁ ≤ 3 / 2) (hT₁ : 20 ≤ T₁)
    (hB_cut_nn : 0 ≤ B_cut) (hB_vert_nn : 0 ≤ B_vert)
    (havoid_hor : ∀ ρ ∈ riemannZetaZeros, ρ.re ∈ Icc (1 / 2 : ℝ) 2 → ρ.im ≠ T₁ ∧ ρ.im ≠ -T₁)
    (havoid_vert : ∀ ρ ∈ riemannZetaZeros, |ρ.im| ≤ T₁ → ρ.re ≠ σ_half)
    (hcut_bound : ∀ σ ∈ Icc (1 / 2 : ℝ) 2,
      ‖logDeriv riemannZeta ((σ : ℂ) + I * (T₁ : ℂ))‖ ≤ B_cut ∧
      ‖logDeriv riemannZeta ((σ : ℂ) - I * (T₁ : ℂ))‖ ≤ B_cut)
    (hvert_bound : ∀ t ∈ Icc (-T₁) T₁,
      ‖logDeriv riemannZeta ((σ_half : ℂ) + I * (t : ℂ))‖ ≤ B_vert) :
    ∃ S_high : Finset ℂ,
      (∀ ρ ∈ S_high, ρ ∈ riemannZetaZeros ∧ (5 / 8 : ℝ) ≤ ρ.re ∧ |ρ.im| ≤ T₁) ∧
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t : ℝ in (-T₁)..T₁,
            (-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) *
              K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)) -
          K_y u₀ η 1‖ ≤
        1600 * T₁ * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8)) +
          320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_high, Real.exp (u₀ * ρ.re)) +
          256 * B_cut * Real.exp (u₀ * σ₁) / (Real.pi * η ^ 4 * T₁ ^ 4) +
          16 * T₁ * B_vert * Real.exp (u₀ * σ_half) / Real.pi := by
  have hT₁_pos : 0 < T₁ := by linarith
  have hab : σ_half ≤ σ₁ := le_of_lt (lt_trans hσ_lt1 hσ₁_gt1)
  have hmTT : -T₁ ≤ T₁ := by linarith
  -- Finite bad ordinate set `B_bad = {0} ∪ im(Z_box)`
  have hZ_box_fin : ((Icc (1 / 2 : ℝ) 2 ×ℂ Icc (-T₁) T₁) ∩ riemannZetaZeros).Finite :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite
  let Z_box : Finset ℂ := hZ_box_fin.toFinset
  let B_bad : Finset ℝ := insert (0 : ℝ) (Z_box.image Complex.im)
  -- Non-recursive perturbed grid `t 0 = -T₁ < t 1 < ... < t M = T₁`
  let M : ℕ := 4 * ⌈T₁⌉₊ + 4
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_gt : 4 * T₁ < (M : ℝ) := by
    have hceil : T₁ ≤ (⌈T₁⌉₊ : ℝ) := Nat.le_ceil T₁
    have hcr : (M : ℝ) = 4 * (⌈T₁⌉₊ : ℝ) + 4 := by dsimp [M]; push_cast; ring
    linarith
  have hM_le : (M : ℝ) ≤ 5 * T₁ := by
    have hceil : (⌈T₁⌉₊ : ℝ) < T₁ + 1 := Nat.ceil_lt_add_one hT₁_pos.le
    have hcr : (M : ℝ) = 4 * (⌈T₁⌉₊ : ℝ) + 4 := by dsimp [M]; push_cast; ring
    linarith
  let Δ : ℝ := 2 * T₁ / (M : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_lt : Δ < 1 / 2 := by
    dsimp [Δ]
    rw [div_lt_iff₀ hM_pos]
    linarith
  have hΔ2_pos : 0 < Δ / 2 := by positivity
  let u : ℕ → ℝ := fun j => -T₁ + (j : ℝ) * Δ
  let t : ℕ → ℝ := fun j =>
    if j = 0 then -T₁
    else if j = M then T₁
    else Classical.choose (exists_midpoint_avoiding_finset (a := u j) (W := Δ / 2) hΔ2_pos B_bad)
  have ht0 : t 0 = -T₁ := by simp [t]
  have htM : t M = T₁ := by
    have hM0 : M ≠ 0 := by omega
    simp [t, hM0]
  have ht_box : ∀ j ≤ M, u j ≤ t j ∧ t j ≤ u j + Δ / 2 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simp [t, u]; linarith
    by_cases hjM : j = M
    · subst hjM
      have huM : u M = T₁ := by dsimp [u, Δ]; field_simp [hM_pos.ne']; ring
      simp [t, hj0, huM]; linarith
    · simp only [t, hj0, hjM, ↓reduceIte]
      exact (Classical.choose_spec
        (exists_midpoint_avoiding_finset (a := u j) (W := Δ / 2) hΔ2_pos B_bad)).1
  have ht_strict : ∀ k < M, t k < t (k + 1) ∧ t (k + 1) - t k ≤ 1 := by
    intro k hk
    obtain ⟨hk_lo, hk_hi⟩ := ht_box k hk.le
    obtain ⟨hk1_lo, hk1_hi⟩ := ht_box (k + 1) (Nat.succ_le_of_lt hk)
    have hu_step : u (k + 1) = u k + Δ := by dsimp [u]; push_cast; ring
    constructor <;> linarith
  have ht_bounds_T₁ : ∀ j ≤ M, -T₁ ≤ t j ∧ t j ≤ T₁ := by
    intro j hj
    have hle : ∀ a b : ℕ, a ≤ b → b ≤ M → t a ≤ t b := by
      intro a b hab' hbM
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab'
      induction m with
      | zero => exact le_rfl
      | succ m ih => exact (ih (Nat.le_add_right a m) (by omega)).trans (ht_strict (a + m) (by omega)).1.le
    exact ⟨ht0 ▸ hle 0 j (Nat.zero_le j) hj, htM ▸ hle j M hj le_rfl⟩
  have ht_avoid : ∀ j ≤ M, t j ∉ B_bad := by
    intro j hj hmem
    by_cases hj0 : j = 0
    · subst hj0
      rw [ht0] at hmem
      rcases Finset.mem_insert.mp hmem with h0 | himg
      · linarith
      · obtain ⟨ρ, hρZ, hρ_im⟩ := Finset.mem_image.mp himg
        obtain ⟨⟨hρ_re, _⟩, hρ_zero⟩ := hZ_box_fin.mem_toFinset.mp hρZ
        exact (havoid_hor ρ hρ_zero hρ_re).2 hρ_im
    by_cases hjM : j = M
    · subst hjM
      rw [htM] at hmem
      rcases Finset.mem_insert.mp hmem with h0 | himg
      · linarith
      · obtain ⟨ρ, hρZ, hρ_im⟩ := Finset.mem_image.mp himg
        obtain ⟨⟨hρ_re, _⟩, hρ_zero⟩ := hZ_box_fin.mem_toFinset.mp hρZ
        exact (havoid_hor ρ hρ_zero hρ_re).1 hρ_im
    · have hspec := (Classical.choose_spec
        (exists_midpoint_avoiding_finset (a := u j) (W := Δ / 2) hΔ2_pos B_bad)).2 (t j) hmem
      simp only [t, hj0, hjM, ↓reduceIte] at hspec
      rw [sub_self, abs_zero] at hspec
      have hpos : 0 < (Δ / 2) / (2 * ((B_bad.card : ℝ) + 1)) := by positivity
      linarith
  have ht_ne0 : ∀ j ≤ M, t j ≠ 0 := fun j hj h0 =>
    ht_avoid j hj (h0 ▸ Finset.mem_insert_self 0 _)
  let F_int : ℂ → ℂ := fun z => (-logDeriv riemannZeta z) * K_y u₀ η z
  -- Per-strip residue decomposition
  have hstrip_ex : ∀ k : ℕ, k < M →
      ∃ zeros : List ℂ,
        (∀ ρ ∈ zeros, ρ ∈ riemannZetaZeros) ∧
        (zeros.length : ℝ) ≤ 20 * Real.log (T₁ + 20) ∧
        boxBoundaryIntegral F_int σ_half σ₁ (t k) (t (k + 1)) =
          (if (1 : ℂ) ∈ Ioo σ_half σ₁ ×ℂ Ioo (t k) (t (k + 1)) then 2 * (Real.pi : ℂ) * I * K_y u₀ η 1 else 0) -
            (zeros.map (fun ρ =>
              if ρ ∈ Ioo σ_half σ₁ ×ℂ Ioo (t k) (t (k + 1)) then 2 * (Real.pi : ℂ) * I * K_y u₀ η ρ else 0)).sum := by
    intro k hk
    obtain ⟨hk_lt, hk_len⟩ := ht_strict k hk
    obtain ⟨hk_loT, _⟩ := ht_bounds_T₁ k hk.le
    obtain ⟨_, hk1_hiT⟩ := ht_bounds_T₁ (k + 1) (Nat.succ_le_of_lt hk)
    have hbd_no_z : ∀ z : ℂ, memBoxBoundary σ_half σ₁ (t k) (t (k + 1)) z → z ∉ riemannZetaZeros := by
      intro z hz hzz
      rcases hz with ⟨hz_re, hz_im | hz_im⟩ | ⟨hz_im, hz_re | hz_re⟩
      · have hz_in : z ∈ Z_box := hZ_box_fin.mem_toFinset.mpr
          ⟨⟨⟨hσ_lo.trans hz_re.1, hz_re.2.trans (by linarith)⟩,
            ⟨by linarith, by linarith⟩⟩, hzz⟩
        exact ht_avoid k hk.le (Finset.mem_insert_of_mem (hz_im ▸ Finset.mem_image_of_mem Complex.im hz_in))
      · have hz_in : z ∈ Z_box := hZ_box_fin.mem_toFinset.mpr
          ⟨⟨⟨hσ_lo.trans hz_re.1, hz_re.2.trans (by linarith)⟩,
            ⟨by linarith, by linarith⟩⟩, hzz⟩
        exact ht_avoid (k + 1) (Nat.succ_le_of_lt hk)
          (Finset.mem_insert_of_mem (hz_im ▸ Finset.mem_image_of_mem Complex.im hz_in))
      · exact havoid_vert z hzz (abs_le.mpr ⟨by linarith [hz_im.1], by linarith [hz_im.2]⟩) hz_re
      · exact riemannZeta_ne_zero_of_one_le_re (by linarith) hzz
    obtain ⟨zeros, hz_zeta, hlen_mid, hbox_k⟩ :=
      strip_boxBoundaryIntegral_neg_logDeriv_zeta u₀ η hσ_lo hσ_lt1 hσ₁_gt1 hσ₁_hi hk_lt hk_len
        (ht_ne0 k hk.le) (ht_ne0 (k + 1) (Nat.succ_le_of_lt hk)) hbd_no_z
    have hmid_abs : |(t k + t (k + 1)) / 2| ≤ T₁ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hlog_mid : Real.log (|(t k + t (k + 1)) / 2| + 20) ≤ Real.log (T₁ + 20) :=
      Real.log_le_log (by positivity) (by linarith)
    exact ⟨zeros, hz_zeta, hlen_mid.trans (by linarith), hbox_k⟩
  let zeros_k : ℕ → List ℂ := fun k =>
    if hk : k < M then Classical.choose (hstrip_ex k hk) else []
  have hz_k_spec : ∀ k < M,
      (∀ ρ ∈ zeros_k k, ρ ∈ riemannZetaZeros) ∧
      ((zeros_k k).length : ℝ) ≤ 20 * Real.log (T₁ + 20) ∧
      boxBoundaryIntegral F_int σ_half σ₁ (t k) (t (k + 1)) =
        (if (1 : ℂ) ∈ Ioo σ_half σ₁ ×ℂ Ioo (t k) (t (k + 1)) then 2 * (Real.pi : ℂ) * I * K_y u₀ η 1 else 0) -
          ((zeros_k k).map (fun ρ =>
            if ρ ∈ Ioo σ_half σ₁ ×ℂ Ioo (t k) (t (k + 1)) then 2 * (Real.pi : ℂ) * I * K_y u₀ η ρ else 0)).sum := by
    intro k hk
    dsimp [zeros_k]
    rw [dite_eq_left hk]
    exact Classical.choose_spec (hstrip_ex k hk)
  -- Vertical telescoping of `boxBoundaryIntegral F_int σ_half σ₁`
  have hright_cont : ContinuousOn (fun y : ℝ => F_int ((σ₁ : ℂ) + (y : ℂ) * I)) (Icc (t 0) (t M)) :=
    ((continuous_neg_logDeriv_riemannZeta_vertical hσ₁_gt1).mul
      ((differentiable_K_y u₀ η).continuous.comp (by fun_prop))).continuousOn
  have hleft_cont : ContinuousOn (fun y : ℝ => F_int ((σ_half : ℂ) + (y : ℂ) * I)) (Icc (t 0) (t M)) := by
    rw [ht0, htM]
    have hld_on : ContinuousOn (logDeriv riemannZeta)
        {z : ℂ | z.re = σ_half ∧ z.im ∈ Icc (-T₁) T₁} :=
      continuousOn_logDeriv_riemannZeta
        (fun z hz h1 => by rw [h1] at hz; norm_num at hz; linarith [hz.1])
        (fun z hz hzz => havoid_vert z hzz (abs_le.mpr hz.2) hz.1)
    have hcomp : ContinuousOn (fun y : ℝ => -logDeriv riemannZeta ((σ_half : ℂ) + (y : ℂ) * I))
        (Icc (-T₁) T₁) :=
      (hld_on.comp (by fun_prop) fun y hy => ⟨by simp, by simpa using hy⟩).neg
    exact hcomp.mul (((differentiable_K_y u₀ η).continuous.comp (by fun_prop)).continuousOn)
  have hbox_sum : boxBoundaryIntegral F_int σ_half σ₁ (-T₁) T₁ =
      2 * (Real.pi : ℂ) * I * K_y u₀ η 1 -
        ∑ k ∈ Finset.range M,
          ((zeros_k k).map (fun ρ =>
            if ρ ∈ Ioo σ_half σ₁ ×ℂ Ioo (t k) (t (k + 1)) then 2 * (Real.pi : ℂ) * I * K_y u₀ η ρ else 0)).sum := by
    rw [← ht0, ← htM, ← sum_boxBoundaryIntegral_strips hM1 t
      (fun k hk => (ht_strict k hk).1.le) hright_cont hleft_cont]
    have hcongr : (∑ k ∈ Finset.range M, boxBoundaryIntegral F_int σ_half σ₁ (t k) (t (k + 1))) =
        ∑ k ∈ Finset.range M,
          ((if (1 : ℂ) ∈ Ioo σ_half σ₁ ×ℂ Ioo (t k) (t (k + 1)) then 2 * (Real.pi : ℂ) * I * K_y u₀ η 1 else 0) -
            ((zeros_k k).map (fun ρ =>
              if ρ ∈ Ioo σ_half σ₁ ×ℂ Ioo (t k) (t (k + 1)) then 2 * (Real.pi : ℂ) * I * K_y u₀ η ρ else 0)).sum) :=
      Finset.sum_congr rfl fun k hk => (hz_k_spec k (Finset.mem_range.mp hk)).2.2
    rw [hcongr, Finset.sum_sub_distrib]
    congr 1
    have hpole_iff : ∀ k : ℕ,
        ((1 : ℂ) ∈ Ioo σ_half σ₁ ×ℂ Ioo (t k) (t (k + 1))) ↔ (t k < 0 ∧ 0 < t (k + 1)) := by
      intro k
      simp [Complex.mem_reProdIm, hσ_lt1, hσ₁_gt1]
    simp_rw [hpole_iff]
    rw [sum_ite_strict_strip t (fun k hk => (ht_strict k hk).1) ht_ne0, ht0, htM]
    have h0_in : -T₁ < 0 ∧ 0 < T₁ := ⟨by linarith, hT₁_pos⟩
    rw [ite_eq_left h0_in]
  -- Factor `2 * π * I` out of the zeros sum and divide by `2 * π * I`
  let l_k : ℕ → List ℂ := fun k =>
    (zeros_k k).filter (fun ρ => decide (ρ ∈ Ioo σ_half σ₁ ×ℂ Ioo (t k) (t (k + 1))))
  have hlist_factor : ∀ k : ℕ,
      ((zeros_k k).map (fun ρ =>
        if ρ ∈ Ioo σ_half σ₁ ×ℂ Ioo (t k) (t (k + 1)) then 2 * (Real.pi : ℂ) * I * K_y u₀ η ρ else 0)).sum =
      (2 * (Real.pi : ℂ) * I) * ((l_k k).map (K_y u₀ η)).sum := by
    intro k
    dsimp [l_k]
    induction (zeros_k k) with
    | nil => simp
    | cons r rs ih =>
      by_cases hr : r ∈ Ioo σ_half σ₁ ×ℂ Ioo (t k) (t (k + 1))
      · simp [hr, ih, mul_add]
      · simp [hr, ih]
  simp_rw [hlist_factor, ← Finset.mul_sum] at hbox_sum
  -- Relate `right / (2π) - K_y 1` to zeros sum + bottom + top + left
  have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have hright_eq :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ in (-T₁)..T₁, F_int ((σ₁ : ℂ) + (y : ℂ) * I)) - K_y u₀ η 1 =
      -(∑ k ∈ Finset.range M, ((l_k k).map (K_y u₀ η)).sum) -
        ((∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)) -
          I * (∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I))) /
          (2 * (Real.pi : ℂ) * I) := by
    unfold boxBoundaryIntegral at hbox_sum
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hmul : (2 * (Real.pi : ℂ) * I) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ y : ℝ in (-T₁)..T₁, F_int ((σ₁ : ℂ) + (y : ℂ) * I)) - K_y u₀ η 1) =
        (2 * (Real.pi : ℂ) * I) *
          (-(∑ k ∈ Finset.range M, ((l_k k).map (K_y u₀ η)).sum) -
            ((∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)) -
              I * (∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I))) /
              (2 * (Real.pi : ℂ) * I)) := by
      have h1 : (2 * (Real.pi : ℂ) * I) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = I := by
        push_cast; field_simp [hpi_c]
      have h2 : (2 * (Real.pi : ℂ) * I) *
          (((∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)) -
            I * (∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I))) /
            (2 * (Real.pi : ℂ) * I)) =
          (∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)) -
            I * (∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I)) :=
        mul_div_cancel₀ _ h2pi_ne
      calc (2 * (Real.pi : ℂ) * I) *
              (((1 / (2 * Real.pi) : ℝ) : ℂ) *
                (∫ y : ℝ in (-T₁)..T₁, F_int ((σ₁ : ℂ) + (y : ℂ) * I)) - K_y u₀ η 1)
          = ((2 * (Real.pi : ℂ) * I) * ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
              (∫ y : ℝ in (-T₁)..T₁, F_int ((σ₁ : ℂ) + (y : ℂ) * I)) -
              (2 * (Real.pi : ℂ) * I) * K_y u₀ η 1 := by ring
        _ = I * (∫ y : ℝ in (-T₁)..T₁, F_int ((σ₁ : ℂ) + (y : ℂ) * I)) -
              (2 * (Real.pi : ℂ) * I) * K_y u₀ η 1 := by rw [h1]
        _ = -(2 * (Real.pi : ℂ) * I) * (∑ k ∈ Finset.range M, ((l_k k).map (K_y u₀ η)).sum) -
              ((∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)) -
                (∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)) -
                I * (∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I))) := by
            linear_combination hbox_sum
        _ = (2 * (Real.pi : ℂ) * I) * (-(∑ k ∈ Finset.range M, ((l_k k).map (K_y u₀ η)).sum)) -
              (2 * (Real.pi : ℂ) * I) *
                (((∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)) -
                  (∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)) -
                  I * (∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I))) /
                  (2 * (Real.pi : ℂ) * I)) := by rw [h2]; ring
        _ = _ := (mul_sub _ _ _).symm
    exact mul_left_cancel₀ h2pi_ne hmul
  -- Bound the bottom, top, and left contour integrals
  have hbot_norm : ‖∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)‖ ≤
      256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4) := by
    have hb : ∀ x ∈ Set.uIoc σ_half σ₁,
        ‖F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)‖ ≤
          256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      dsimp [F_int]
      rw [norm_mul, norm_neg]
      have hz_eq : ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I) = (x : ℂ) - I * (T₁ : ℂ) := by push_cast; ring
      have hld : ‖logDeriv riemannZeta ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)‖ ≤ B_cut := by
        rw [hz_eq]
        exact (hcut_bound x ⟨hσ_lo.trans hx.1.le, hx.2.trans (by linarith)⟩).2
      have hK := norm_K_y_le_div_fourth u₀ hη0 hη4 (s := (x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)
        (by simp; exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (by simp; linarith)
      simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero, sub_self, add_zero,
        add_im, mul_im, mul_one, zero_add, abs_neg, abs_of_pos hT₁_pos] at hK
      have hexp_mono : Real.exp (u₀ * x) ≤ Real.exp (u₀ * σ₁) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hu₀)
      calc ‖logDeriv riemannZeta ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)‖ *
              ‖K_y u₀ η ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)‖
          ≤ B_cut * (256 * Real.exp (u₀ * x) / (η ^ 4 * T₁ ^ 4)) :=
            mul_le_mul hld hK (norm_nonneg _) hB_cut_nn
        _ ≤ B_cut * (256 * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by linarith) (by positivity)) hB_cut_nn
        _ = 256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4) := by ring
    calc ‖∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)‖
        ≤ (256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4)) * |σ₁ - σ_half| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hb
      _ ≤ (256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4)) * 1 := by
          rw [abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4) := mul_one _
  have htop_norm : ‖∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)‖ ≤
      256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4) := by
    have hb : ∀ x ∈ Set.uIoc σ_half σ₁,
        ‖F_int ((x : ℂ) + (T₁ : ℂ) * I)‖ ≤
          256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      dsimp [F_int]
      rw [norm_mul, norm_neg]
      have hz_eq : ((x : ℂ) + (T₁ : ℂ) * I) = (x : ℂ) + I * (T₁ : ℂ) := by ring
      have hld : ‖logDeriv riemannZeta ((x : ℂ) + (T₁ : ℂ) * I)‖ ≤ B_cut := by
        rw [hz_eq]
        exact (hcut_bound x ⟨hσ_lo.trans hx.1.le, hx.2.trans (by linarith)⟩).1
      have hK := norm_K_y_le_div_fourth u₀ hη0 hη4 (s := (x : ℂ) + (T₁ : ℂ) * I)
        (by simp; exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (by simp; linarith)
      simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero, sub_self, add_zero,
        add_im, mul_im, mul_one, zero_add, abs_of_pos hT₁_pos] at hK
      have hexp_mono : Real.exp (u₀ * x) ≤ Real.exp (u₀ * σ₁) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hu₀)
      calc ‖logDeriv riemannZeta ((x : ℂ) + (T₁ : ℂ) * I)‖ *
              ‖K_y u₀ η ((x : ℂ) + (T₁ : ℂ) * I)‖
          ≤ B_cut * (256 * Real.exp (u₀ * x) / (η ^ 4 * T₁ ^ 4)) :=
            mul_le_mul hld hK (norm_nonneg _) hB_cut_nn
        _ ≤ B_cut * (256 * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by linarith) (by positivity)) hB_cut_nn
        _ = 256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4) := by ring
    calc ‖∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)‖
        ≤ (256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4)) * |σ₁ - σ_half| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hb
      _ ≤ (256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4)) * 1 := by
          rw [abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4) := mul_one _
  have hleft_norm : ‖∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I)‖ ≤
      32 * T₁ * B_vert * Real.exp (u₀ * σ_half) := by
    have hb : ∀ y ∈ Set.uIoc (-T₁) T₁,
        ‖F_int ((σ_half : ℂ) + (y : ℂ) * I)‖ ≤ 16 * B_vert * Real.exp (u₀ * σ_half) := by
      intro y hy
      rw [Set.uIoc_of_le hmTT] at hy
      dsimp [F_int]
      rw [norm_mul, norm_neg]
      have hz_eq : ((σ_half : ℂ) + (y : ℂ) * I) = (σ_half : ℂ) + I * (y : ℂ) := by ring
      have hld : ‖logDeriv riemannZeta ((σ_half : ℂ) + (y : ℂ) * I)‖ ≤ B_vert := by
        rw [hz_eq]; exact hvert_bound y ⟨hy.1.le, hy.2⟩
      have hK := norm_K_y_le_sixteen u₀ hη0 hη4 (s := (σ_half : ℂ) + (y : ℂ) * I)
        (by simp; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      have hre_eq : (((σ_half : ℂ) + (y : ℂ) * I)).re = σ_half := by simp
      rw [hre_eq] at hK
      calc ‖logDeriv riemannZeta ((σ_half : ℂ) + (y : ℂ) * I)‖ *
              ‖K_y u₀ η ((σ_half : ℂ) + (y : ℂ) * I)‖
          ≤ B_vert * (16 * Real.exp (u₀ * σ_half)) :=
            mul_le_mul hld hK (norm_nonneg _) hB_vert_nn
        _ = 16 * B_vert * Real.exp (u₀ * σ_half) := by ring
    calc ‖∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I)‖
        ≤ (16 * B_vert * Real.exp (u₀ * σ_half)) * |T₁ - (-T₁)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hb
      _ = 32 * T₁ * B_vert * Real.exp (u₀ * σ_half) := by
          rw [show T₁ - (-T₁) = 2 * T₁ by ring, abs_of_pos (by positivity)]
          ring
  -- Split `l_k k` into `ρ.re < 5 / 8` and `5 / 8 ≤ ρ.re` and merge high zeros into `S_high`
  let S_k : ℕ → Finset ℂ := fun k =>
    ((l_k k).filter (fun ρ => decide ((5 / 8 : ℝ) ≤ ρ.re))).toFinset
  let S_high : Finset ℂ := (Finset.range M).biUnion S_k
  have hSk_spec : ∀ k < M, ∀ ρ ∈ S_k k,
      ρ ∈ riemannZetaZeros ∧ (5 / 8 : ℝ) ≤ ρ.re ∧ t k < ρ.im ∧ ρ.im < t (k + 1) := by
    intro k hk ρ hρ
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hρ
    obtain ⟨hρ_lk, hρ_58⟩ := hρ
    dsimp [l_k] at hρ_lk
    rw [List.mem_filter, decide_eq_true_eq] at hρ_lk
    exact ⟨(hz_k_spec k hk).1 ρ hρ_lk.1, hρ_58, hρ_lk.2.2.1, hρ_lk.2.2.2⟩
  have hShigh_spec : ∀ ρ ∈ S_high, ρ ∈ riemannZetaZeros ∧ (5 / 8 : ℝ) ≤ ρ.re ∧ |ρ.im| ≤ T₁ := by
    intro ρ hρ
    obtain ⟨k, hk_mem, hρk⟩ := Finset.mem_biUnion.mp hρ
    have hk : k < M := Finset.mem_range.mp hk_mem
    obtain ⟨hz, h58, him1, him2⟩ := hSk_spec k hk ρ hρk
    obtain ⟨htk_lo, _⟩ := ht_bounds_T₁ k hk.le
    obtain ⟨_, htk1_hi⟩ := ht_bounds_T₁ (k + 1) (Nat.succ_le_of_lt hk)
    exact ⟨hz, h58, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hSk_disj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) S_k := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    rw [Function.onFun, Finset.disjoint_left]
    intro ρ hρ1 hρ2
    obtain ⟨_, _, h1_lo, h1_hi⟩ := hSk_spec k₁ hk₁ ρ hρ1
    obtain ⟨_, _, h2_lo, h2_hi⟩ := hSk_spec k₂ hk₂ ρ hρ2
    have hmono : ∀ a b : ℕ, a ≤ b → b ≤ M → t a ≤ t b := by
      intro a b hab' hbM
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab'
      induction m with
      | zero => exact le_rfl
      | succ m ih => exact (ih (Nat.le_add_right a m) (by omega)).trans (ht_strict (a + m) (by omega)).1.le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := hmono (k₁ + 1) k₂ hlt hk₂.le
      linarith
    · have hle := hmono (k₂ + 1) k₁ hgt hk₁.le
      linarith
  have hper_k : ∀ k ∈ Finset.range M,
      ‖((l_k k).map (K_y u₀ η)).sum‖ ≤
        320 * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8)) +
          320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_k k, Real.exp (u₀ * ρ.re)) := by
    intro k hk_mem
    have hk : k < M := Finset.mem_range.mp hk_mem
    have hlen_zk : ((zeros_k k).length : ℝ) ≤ 20 * Real.log (T₁ + 20) := (hz_k_spec k hk).2.1
    have hlog_nn : 0 ≤ Real.log (T₁ + 20) := Real.log_nonneg (by linarith)
    -- Bound norm of list sum by real list sum of `16 * exp (u₀ * ρ.re)`
    have hnorm_lk : ∀ ρ ∈ l_k k, ‖K_y u₀ η ρ‖ ≤ 16 * Real.exp (u₀ * ρ.re) := by
      intro ρ hρ
      dsimp [l_k] at hρ
      rw [List.mem_filter, decide_eq_true_eq] at hρ
      exact norm_K_y_le_sixteen u₀ hη0 hη4
        (abs_le.mpr ⟨by linarith [hρ.2.1.1], by linarith [hρ.2.1.2]⟩)
    have hsum_norm_gen : ∀ xs : List ℂ,
        (∀ ρ ∈ xs, ‖K_y u₀ η ρ‖ ≤ 16 * Real.exp (u₀ * ρ.re)) →
        ‖(xs.map (K_y u₀ η)).sum‖ ≤ (xs.map (fun ρ => 16 * Real.exp (u₀ * ρ.re))).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons r rs ih =>
        intro hxs
        simp only [List.map_cons, List.sum_cons]
        exact (norm_add_le _ _).trans
          (add_le_add (hxs r List.mem_cons_self)
            (ih fun w hw => hxs w (List.mem_cons_of_mem r hw)))
    have hsum_norm := hsum_norm_gen (l_k k) hnorm_lk
    -- Split `l_k k` into `ρ.re < 5 / 8` and `5 / 8 ≤ ρ.re`
    let l_hi : List ℂ := (l_k k).filter (fun ρ => decide ((5 / 8 : ℝ) ≤ ρ.re))
    let l_lo : List ℂ := (l_k k).filter (fun ρ => !decide ((5 / 8 : ℝ) ≤ ρ.re))
    have hsplit_list :
        ((l_k k).map (fun ρ => 16 * Real.exp (u₀ * ρ.re))).sum =
          (l_lo.map (fun ρ => 16 * Real.exp (u₀ * ρ.re))).sum +
            (l_hi.map (fun ρ => 16 * Real.exp (u₀ * ρ.re))).sum := by
      dsimp [l_lo, l_hi]
      clear * -
      induction (l_k k) with
      | nil => simp
      | cons r rs ih =>
        by_cases h58 : (5 / 8 : ℝ) ≤ r.re
        · simp [h58, ih]; ring
        · simp [h58, ih]; ring
    have hlo_bound : (l_lo.map (fun ρ => 16 * Real.exp (u₀ * ρ.re))).sum ≤
        320 * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8)) := by
      have hterm_lo : ∀ ρ ∈ l_lo, 16 * Real.exp (u₀ * ρ.re) ≤ 16 * Real.exp (u₀ * (5 / 8)) := by
        intro ρ hρ
        dsimp [l_lo] at hρ
        rw [List.mem_filter] at hρ
        have hlt : ρ.re < 5 / 8 := by simpa using hρ.2
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hu₀)) (by norm_num)
      have hsum_le_len_gen : ∀ xs : List ℂ,
          (∀ ρ ∈ xs, 16 * Real.exp (u₀ * ρ.re) ≤ 16 * Real.exp (u₀ * (5 / 8))) →
          (xs.map (fun ρ => 16 * Real.exp (u₀ * ρ.re))).sum ≤
            (xs.length : ℝ) * (16 * Real.exp (u₀ * (5 / 8))) := by
        intro xs
        induction xs with
        | nil => simp
        | cons r rs ih =>
          intro hxs
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hr := hxs r List.mem_cons_self
          have hrs := ih fun w hw => hxs w (List.mem_cons_of_mem r hw)
          linarith
      have hsum_le_len := hsum_le_len_gen l_lo hterm_lo
      have hlen_lo : (l_lo.length : ℝ) ≤ 20 * Real.log (T₁ + 20) := by
        have hnat : l_lo.length ≤ (zeros_k k).length :=
          (List.length_filter_le _ _).trans (List.length_filter_le _ _)
        exact (Nat.cast_le.mpr hnat).trans hlen_zk
      calc (l_lo.map (fun ρ => 16 * Real.exp (u₀ * ρ.re))).sum
          ≤ (20 * Real.log (T₁ + 20)) * (16 * Real.exp (u₀ * (5 / 8))) :=
            hsum_le_len.trans (mul_le_mul_of_nonneg_right hlen_lo (by positivity))
        _ = 320 * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8)) := by ring
    have hhi_bound : (l_hi.map (fun ρ => 16 * Real.exp (u₀ * ρ.re))).sum ≤
        320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_k k, Real.exp (u₀ * ρ.re)) := by
      have h1 := list_map_sum_le_length_mul_toFinset_sum l_hi
        (fun ρ => 16 * Real.exp (u₀ * ρ.re)) (fun _ _ => by positivity)
      have hlen_hi : (l_hi.length : ℝ) ≤ 20 * Real.log (T₁ + 20) := by
        have hnat : l_hi.length ≤ (zeros_k k).length :=
          (List.length_filter_le _ _).trans (List.length_filter_le _ _)
        exact (Nat.cast_le.mpr hnat).trans hlen_zk
      have hfin_eq : ∑ ρ ∈ l_hi.toFinset, 16 * Real.exp (u₀ * ρ.re) =
          16 * ∑ ρ ∈ S_k k, Real.exp (u₀ * ρ.re) := by
        dsimp [S_k, l_hi]
        rw [Finset.mul_sum]
      rw [hfin_eq] at h1
      have hsum_nn : 0 ≤ 16 * ∑ ρ ∈ S_k k, Real.exp (u₀ * ρ.re) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      calc (l_hi.map (fun ρ => 16 * Real.exp (u₀ * ρ.re))).sum
          ≤ (20 * Real.log (T₁ + 20)) * (16 * ∑ ρ ∈ S_k k, Real.exp (u₀ * ρ.re)) :=
            h1.trans (mul_le_mul_of_nonneg_right hlen_hi hsum_nn)
        _ = 320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_k k, Real.exp (u₀ * ρ.re)) := by ring
    linarith
  have hzeros_total :
      ‖∑ k ∈ Finset.range M, ((l_k k).map (K_y u₀ η)).sum‖ ≤
        1600 * T₁ * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8)) +
          320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_high, Real.exp (u₀ * ρ.re)) := by
    have hbiUnion_eq : (∑ k ∈ Finset.range M, ∑ ρ ∈ S_k k, Real.exp (u₀ * ρ.re)) =
        ∑ ρ ∈ S_high, Real.exp (u₀ * ρ.re) :=
      (Finset.sum_biUnion hSk_disj).symm
    have hlog_nn : 0 ≤ Real.log (T₁ + 20) := Real.log_nonneg (by linarith)
    calc ‖∑ k ∈ Finset.range M, ((l_k k).map (K_y u₀ η)).sum‖
        ≤ ∑ k ∈ Finset.range M, ‖((l_k k).map (K_y u₀ η)).sum‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range M,
            (320 * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8)) +
              320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_k k, Real.exp (u₀ * ρ.re))) :=
          Finset.sum_le_sum hper_k
      _ = (M : ℝ) * (320 * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8))) +
            320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_high, Real.exp (u₀ * ρ.re)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, hbiUnion_eq]
      _ ≤ (5 * T₁) * (320 * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8))) +
            320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_high, Real.exp (u₀ * ρ.re)) := by
          gcongr
      _ = 1600 * T₁ * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8)) +
            320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_high, Real.exp (u₀ * ρ.re)) := by ring
  refine ⟨S_high, hShigh_spec, ?_⟩
  change ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ in (-T₁)..T₁, F_int ((σ₁ : ℂ) + (y : ℂ) * I)) - K_y u₀ η 1‖ ≤ _
  rw [hright_eq]
  have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
  have hsides_norm :
      ‖((∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)) -
          I * (∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I))) /
          (2 * (Real.pi : ℂ) * I)‖ ≤
        256 * B_cut * Real.exp (u₀ * σ₁) / (Real.pi * η ^ 4 * T₁ ^ 4) +
          16 * T₁ * B_vert * Real.exp (u₀ * σ_half) / Real.pi := by
    rw [norm_div, h2pi_norm]
    have htri :
        ‖(∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)) -
            I * (∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I))‖ ≤
          (256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4) +
            256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4)) +
            32 * T₁ * B_vert * Real.exp (u₀ * σ_half) := by
      calc ‖(∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)) -
              I * (∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I))‖
          ≤ ‖(∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I))‖ +
              ‖I * (∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I))‖ := norm_sub_le _ _
        _ ≤ (‖∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + ((-T₁ : ℝ) : ℂ) * I)‖ +
              ‖∫ x : ℝ in σ_half..σ₁, F_int ((x : ℂ) + (T₁ : ℂ) * I)‖) +
              ‖∫ y : ℝ in (-T₁)..T₁, F_int ((σ_half : ℂ) + (y : ℂ) * I)‖ := by
            gcongr
            · exact norm_sub_le _ _
            · rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ _ := add_le_add (add_le_add hbot_norm htop_norm) hleft_norm
    calc ‖_‖ / (2 * Real.pi)
        ≤ ((256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4) +
            256 * B_cut * Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 4)) +
            32 * T₁ * B_vert * Real.exp (u₀ * σ_half)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right htri (by positivity)
      _ = 256 * B_cut * Real.exp (u₀ * σ₁) / (Real.pi * η ^ 4 * T₁ ^ 4) +
            16 * T₁ * B_vert * Real.exp (u₀ * σ_half) / Real.pi := by
          have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi_ne, hη0.ne', hT₁_pos.ne']
          ring
  calc ‖-(∑ k ∈ Finset.range M, ((l_k k).map (K_y u₀ η)).sum) - _‖
      ≤ ‖-(∑ k ∈ Finset.range M, ((l_k k).map (K_y u₀ η)).sum)‖ + ‖_‖ := norm_sub_le _ _
    _ = ‖∑ k ∈ Finset.range M, ((l_k k).map (K_y u₀ η)).sum‖ + ‖_‖ := by rw [norm_neg]
    _ ≤ (1600 * T₁ * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8)) +
          320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_high, Real.exp (u₀ * ρ.re))) +
          (256 * B_cut * Real.exp (u₀ * σ₁) / (Real.pi * η ^ 4 * T₁ ^ 4) +
            16 * T₁ * B_vert * Real.exp (u₀ * σ_half) / Real.pi) :=
        add_le_add hzeros_total hsides_norm
    _ = _ := by ring

/-!
## 5. Littlewood ZFR + Carlson Zero-Sum Estimate & Asymptotic Helpers
-/

private lemma antitoneOn_log_div_self :
    AntitoneOn (fun u : ℝ => Real.log u / u) (Ici (Real.exp 1)) := by
  have hderiv : ∀ u : ℝ, Real.exp 1 ≤ u →
      HasDerivAt (fun x : ℝ => Real.log x / x) ((1 - Real.log u) / u ^ 2) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
    have hq := (Real.hasDerivAt_log hu_pos.ne').div (hasDerivAt_id u) hu_pos.ne'
    convert hq using 1
    · rfl
    · dsimp
      rw [inv_mul_cancel₀ hu_pos.ne', mul_one]
  refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 1)) ?_ ?_ ?_
  · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun u hu => (hderiv u (le_of_lt hu)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro u hu
    have hu_le : Real.exp 1 ≤ u := le_of_lt hu
    rw [(hderiv u hu_le).deriv]
    have hlog_ge1 : 1 ≤ Real.log u := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hu_le
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg u)

/-- Uniform Littlewood zero-free width across ALL heights `|ρ.im| ≤ T₁` (absorbing the finite set
of low-height zeros `|ρ.im| ≤ 16`, `5 / 8 ≤ ρ.re < 1` once `T₁ ≥ T_ZFR`). -/
private lemma exists_uniform_zfr_all_heights :
    ∃ (c_ZFR T_ZFR : ℝ), 0 < c_ZFR ∧ 20 ≤ T_ZFR ∧
      ∀ T₁ : ℝ, T_ZFR ≤ T₁ →
        ∀ ρ ∈ riemannZetaZeros, |ρ.im| ≤ T₁ →
          c_ZFR * Real.log (Real.log T₁) / Real.log T₁ ≤ 1 - ρ.re := by
  obtain ⟨c_ZFR, hc_pos, hZFR⟩ := littlewood_zero_free_region
  -- Finite low-height box `[5 / 8, 1] × [-16, 16]`
  have hlow_fin : ((Icc (5 / 8 : ℝ) 1 ×ℂ Icc (-16 : ℝ) 16) ∩ riemannZetaZeros).Finite :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite
  let Z_low : Finset ℂ := hlow_fin.toFinset
  have hlow_gap_pos : ∀ z ∈ Z_low, 0 < 1 - z.re := by
    intro z hz
    have hzz : riemannZeta z = 0 := (hlow_fin.mem_toFinset.mp hz).2
    have hlt1 : z.re < 1 := by
      by_contra hge1
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge1) hzz
    linarith
  let ε_low : ℝ :=
    if hne : Z_low.Nonempty then min (1 / 4) (Z_low.inf' hne (fun z => 1 - z.re)) else (1 / 4)
  have hε_pos : 0 < ε_low := by
    dsimp [ε_low]
    split_ifs with hne
    · exact lt_min (by norm_num) ((Finset.lt_inf'_iff hne).mpr hlow_gap_pos)
    · norm_num
  have hε_le : ε_low ≤ 1 / 4 := by
    dsimp [ε_low]
    split_ifs with hne
    · exact min_le_left _ _
    · exact le_rfl
  have hlow_all : ∀ ρ ∈ riemannZetaZeros, |ρ.im| ≤ 16 → ε_low ≤ 1 - ρ.re := by
    intro ρ hρ him
    by_cases h58 : (5 / 8 : ℝ) ≤ ρ.re
    · have hlt1 : ρ.re < 1 := by
        by_contra hge1
        exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge1) hρ
      have hmem : ρ ∈ Z_low :=
        hlow_fin.mem_toFinset.mpr ⟨⟨⟨h58, hlt1.le⟩, abs_le.mp him⟩, hρ⟩
      dsimp [ε_low]
      split_ifs with hne
      · exact (min_le_right _ _).trans (Finset.inf'_le _ hmem)
      · exact False.elim (hne ⟨ρ, hmem⟩)
    · linarith
  -- Choose `T_ZFR ≥ 20` large enough that `c_ZFR * log(log T_ZFR) / log T_ZFR ≤ ε_low`
  let u_cut : ℝ := max 4 ((2 * c_ZFR / ε_low) ^ 2 + 1)
  let T_ZFR : ℝ := max 20 (Real.exp u_cut)
  have hT_ZFR_ge20 : 20 ≤ T_ZFR := le_max_left _ _
  have hexp1_le_log16 : Real.exp 1 ≤ Real.log 16 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [h16, Real.log_pow]
    push_cast
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  refine ⟨c_ZFR, T_ZFR, hc_pos, hT_ZFR_ge20, fun T₁ hT₁ ρ hρ him => ?_⟩
  have hT₁_ge20 : 20 ≤ T₁ := hT_ZFR_ge20.trans hT₁
  have hlogT₁_ge_e : Real.exp 1 ≤ Real.log T₁ :=
    hexp1_le_log16.trans (Real.log_le_log (by norm_num) (by linarith))
  by_cases him16 : 16 ≤ |ρ.im|
  · have hρ_zfr := hZFR ρ hρ him16
    have hlogρ_ge_e : Real.exp 1 ≤ Real.log |ρ.im| :=
      hexp1_le_log16.trans (Real.log_le_log (by norm_num) him16)
    have hlog_le : Real.log |ρ.im| ≤ Real.log T₁ :=
      Real.log_le_log (by linarith) him
    have hanti := antitoneOn_log_div_self hlogρ_ge_e hlogT₁_ge_e hlog_le
    dsimp only at hanti
    calc c_ZFR * Real.log (Real.log T₁) / Real.log T₁
        = c_ZFR * (Real.log (Real.log T₁) / Real.log T₁) := by ring
      _ ≤ c_ZFR * (Real.log (Real.log |ρ.im|) / Real.log |ρ.im|) :=
          mul_le_mul_of_nonneg_left hanti hc_pos.le
      _ = c_ZFR * Real.log (Real.log |ρ.im|) / Real.log |ρ.im| := by ring
      _ ≤ 1 - ρ.re := by linarith
  · have hlow := hlow_all ρ hρ (le_of_lt (not_le.mp him16))
    have hexp_ucut : Real.exp u_cut ≤ T₁ := (le_max_right _ _).trans hT₁
    have hucut_le : u_cut ≤ Real.log T₁ := by
      rw [← Real.log_exp u_cut]
      exact Real.log_le_log (Real.exp_pos _) hexp_ucut
    set u₁ : ℝ := Real.log T₁
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le (Real.exp_pos 1) hlogT₁_ge_e
    have hlog_u₁ : Real.log u₁ ≤ 2 * u₁ ^ (1 / 2 : ℝ) := by
      have h := Real.log_le_rpow_div hu₁_pos.le (ε := (1 : ℝ) / 2) (by norm_num)
      linarith
    have hsqrt_ge : 2 * c_ZFR / ε_low ≤ u₁ ^ (1 / 2 : ℝ) := by
      have hsq : (2 * c_ZFR / ε_low) ^ 2 ≤ u₁ := by
        have : (2 * c_ZFR / ε_low) ^ 2 + 1 ≤ u_cut := le_max_right _ _
        linarith
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * c_ZFR / ε_low)]
      exact Real.sqrt_le_sqrt hsq
    have hu₁_split : u₁ ^ (1 / 2 : ℝ) * u₁ ^ (1 / 2 : ℝ) = u₁ := by
      rw [← Real.rpow_add hu₁_pos]; norm_num
    have hratio : c_ZFR * Real.log u₁ / u₁ ≤ ε_low := by
      rw [div_le_iff₀ hu₁_pos]
      have hm1 : (2 * c_ZFR / ε_low) * ε_low = 2 * c_ZFR := div_mul_cancel₀ _ hε_pos.ne'
      have hm2 : 2 * c_ZFR ≤ ε_low * u₁ ^ (1 / 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hsqrt_ge hε_pos.le
        linarith
      calc c_ZFR * Real.log u₁
          ≤ c_ZFR * (2 * u₁ ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hlog_u₁ hc_pos.le
        _ = (2 * c_ZFR) * u₁ ^ (1 / 2 : ℝ) := by ring
        _ ≤ (ε_low * u₁ ^ (1 / 2 : ℝ)) * u₁ ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hm2 (by positivity)
        _ = ε_low * (u₁ ^ (1 / 2 : ℝ) * u₁ ^ (1 / 2 : ℝ)) := by ring
        _ = ε_low * u₁ := by rw [hu₁_split]
    exact hratio.trans hlow

/-- Fiberwise Carlson + Littlewood ZFR bound on `∑ ρ ∈ S_high, exp (u₀ * ρ.re)` over distinct zeros
`ρ` of `riemannZeta` with `5 / 8 ≤ ρ.re` and `|ρ.im| ≤ T₁`. -/
private lemma carlson_zfr_high_zeros_sum_le
    {C_Carl c_ZFR u₀ T₁ : ℝ} {A_Carl : ℕ}
    (hC_Carl : 0 < C_Carl) (hu₀ : 2 ≤ u₀) (hT₁_16 : 16 ≤ T₁)
    (hT₁_le_y : T₁ ≤ Real.exp u₀)
    (hT₁_pow4 : T₁ ^ (4 : ℕ) ≤ Real.exp (u₀ / 2))
    (hCarl : ∀ σ : ℝ, 5 / 8 ≤ σ → σ ≤ 1 →
      (((riemannZetaZeros ∩ {s : ℂ | σ ≤ s.re ∧ |s.im| ≤ T₁}).ncard : ℕ) : ℝ) ≤
        C_Carl * T₁ ^ (4 * (1 - σ)) * (Real.log T₁) ^ A_Carl)
    (hZFR_T₁ : ∀ ρ ∈ riemannZetaZeros, |ρ.im| ≤ T₁ →
      c_ZFR * Real.log (Real.log T₁) / Real.log T₁ ≤ 1 - ρ.re)
    (hgain : ((A_Carl + 6 : ℕ) : ℝ) * Real.log u₀ ≤
      (1 / 2 : ℝ) * (c_ZFR * Real.log (Real.log T₁) / Real.log T₁) * u₀)
    (S_high : Finset ℂ)
    (hS : ∀ ρ ∈ S_high, ρ ∈ riemannZetaZeros ∧ (5 / 8 : ℝ) ≤ ρ.re ∧ |ρ.im| ≤ T₁) :
    (∑ ρ ∈ S_high, Real.exp (u₀ * ρ.re)) ≤
      2 * C_Carl * Real.exp 1 * Real.exp u₀ / u₀ ^ 5 := by
  have hu₀_pos : 0 < u₀ := by linarith
  have hT₁_pos : 0 < T₁ := by linarith
  set Δ_ZFR : ℝ := c_ZFR * Real.log (Real.log T₁) / Real.log T₁
  let idx : ℂ → ℕ := fun ρ => ⌊(1 - ρ.re) * u₀⌋₊
  have hmaps : ∀ ρ ∈ S_high, idx ρ ∈ Finset.range (⌊u₀⌋₊ + 1) := by
    intro ρ hρ
    obtain ⟨_, h58, _⟩ := hS ρ hρ
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_mono ?_
    nlinarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hbucket : ∀ j ∈ Finset.range (⌊u₀⌋₊ + 1),
      (∑ ρ ∈ S_high with idx ρ = j, Real.exp (u₀ * ρ.re)) ≤
        C_Carl * Real.exp 1 * Real.exp u₀ / u₀ ^ 6 := by
    intro j _
    set B_j : Finset ℂ := S_high.filter (fun ρ => idx ρ = j)
    rcases B_j.eq_empty_or_nonempty with hemp | ⟨ρ₀, hρ₀_mem⟩
    · rw [hemp, Finset.sum_empty]
      positivity
    · set σ_j : ℝ := max (5 / 8 : ℝ) (1 - ((j : ℝ) + 1) / u₀)
      have hσ_lo : 5 / 8 ≤ σ_j := le_max_left _ _
      have hB_re_ge : ∀ ρ ∈ B_j, σ_j ≤ ρ.re := by
        intro ρ hρB
        obtain ⟨hρS, hρ_idx⟩ := Finset.mem_filter.mp hρB
        obtain ⟨_, h58, _⟩ := hS ρ hρS
        refine max_le h58 ?_
        have hlt : (1 - ρ.re) * u₀ < (j : ℝ) + 1 := by
          rw [← hρ_idx]
          exact Nat.lt_floor_add_one _
        have hdiv : 1 - ρ.re < ((j : ℝ) + 1) / u₀ := (lt_div_iff₀ hu₀_pos).mpr hlt
        linarith
      obtain ⟨hρ₀_S, _⟩ := Finset.mem_filter.mp hρ₀_mem
      obtain ⟨hρ₀_zero, _, hρ₀_im⟩ := hS ρ₀ hρ₀_S
      have hρ₀_zfr : Δ_ZFR ≤ 1 - ρ₀.re := hZFR_T₁ ρ₀ hρ₀_zero hρ₀_im
      have hρ₀_lt1 : ρ₀.re < 1 := by
        by_contra hge1
        exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge1) hρ₀_zero
      have hσ_le_ρ₀ : σ_j ≤ ρ₀.re := hB_re_ge ρ₀ hρ₀_mem
      have hσ_hi : σ_j ≤ 1 := hσ_le_ρ₀.trans hρ₀_lt1.le
      have h1_sub_σ_ge : Δ_ZFR ≤ 1 - σ_j := by linarith
      have h1_sub_σ_nn : 0 ≤ 1 - σ_j := by linarith
      -- Per-zero weight bound `exp (u₀ * ρ.re) ≤ exp 1 * exp (u₀ * σ_j)`
      have hB_exp_le : ∀ ρ ∈ B_j, Real.exp (u₀ * ρ.re) ≤ Real.exp 1 * Real.exp (u₀ * σ_j) := by
        intro ρ hρB
        obtain ⟨hρS, hρ_idx⟩ := Finset.mem_filter.mp hρB
        obtain ⟨hρ_zero, _, _⟩ := hS ρ hρS
        have hlt1 : ρ.re < 1 := by
          by_contra hge1
          exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge1) hρ_zero
        have hfl : (j : ℝ) ≤ (1 - ρ.re) * u₀ := by
          rw [← hρ_idx]
          exact Nat.floor_le (mul_nonneg (by linarith [hlt1]) hu₀_pos.le)
        have h1mr_hi : 1 - ((j : ℝ) + 1) / u₀ ≤ σ_j := le_max_right _ _
        have hm := mul_le_mul_of_nonneg_left h1mr_hi hu₀_pos.le
        have hcancel : u₀ * (1 - ((j : ℝ) + 1) / u₀) = u₀ - ((j : ℝ) + 1) := by
          field_simp [hu₀_pos.ne']
        rw [hcancel] at hm
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      -- Cardinality of `B_j` via `carlson_zero_density`
      let Z_carl : Set ℂ := riemannZetaZeros ∩ {s : ℂ | σ_j ≤ s.re ∧ |s.im| ≤ T₁}
      have hZ_carl_fin : Z_carl.Finite := by
        have hsub : Z_carl ⊆ (Icc (5 / 8 : ℝ) 1 ×ℂ Icc (-T₁) T₁) ∩ riemannZetaZeros := by
          intro z ⟨hzz, hzσ, hzim⟩
          have hlt1 : z.re < 1 := by
            by_contra hge1; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge1) hzz
          exact ⟨⟨⟨hσ_lo.trans hzσ, hlt1.le⟩, abs_le.mp hzim⟩, hzz⟩
        exact ((isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite).subset hsub
      have hBj_sub : (B_j : Set ℂ) ⊆ Z_carl := by
        intro ρ hρB
        rw [Finset.mem_coe] at hρB
        obtain ⟨hρz, _, hρim⟩ := hS ρ (Finset.mem_filter.mp hρB).1
        exact ⟨hρz, hB_re_ge ρ hρB, hρim⟩
      have hcard_le : (B_j.card : ℝ) ≤ C_Carl * T₁ ^ (4 * (1 - σ_j)) * (Real.log T₁) ^ A_Carl := by
        have hn : B_j.card ≤ Z_carl.ncard := by
          rw [← Set.ncard_coe_finset B_j]
          exact Set.ncard_le_ncard hBj_sub hZ_carl_fin
        exact (by exact_mod_cast hn : (B_j.card : ℝ) ≤ (Z_carl.ncard : ℝ)).trans
          (hCarl σ_j hσ_lo hσ_hi)
      -- Combine `T₁ ^ (4 * (1 - σ_j)) * exp (u₀ * σ_j) ≤ exp u₀ / u₀ ^ (A_Carl + 6)`
      have hpow_exp : T₁ ^ (4 * (1 - σ_j)) * Real.exp (u₀ * σ_j) ≤
          Real.exp u₀ / u₀ ^ (A_Carl + 6) := by
        have hT4 : T₁ ^ (4 * (1 - σ_j)) ≤ Real.exp ((u₀ / 2) * (1 - σ_j)) := by
          have h1 : T₁ ^ (4 * (1 - σ_j)) = ((T₁ ^ (4 : ℕ) : ℝ)) ^ (1 - σ_j) := by
            rw [← Real.rpow_natCast T₁ 4, ← Real.rpow_mul hT₁_pos.le]
            push_cast; rfl
          rw [h1]
          calc ((T₁ ^ (4 : ℕ) : ℝ)) ^ (1 - σ_j)
              ≤ (Real.exp (u₀ / 2)) ^ (1 - σ_j) :=
                Real.rpow_le_rpow (by positivity) hT₁_pow4 h1_sub_σ_nn
            _ = Real.exp ((u₀ / 2) * (1 - σ_j)) := by
                rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        have hexp_gain : ((A_Carl + 6 : ℕ) : ℝ) * Real.log u₀ ≤ (1 / 2 : ℝ) * (1 - σ_j) * u₀ := by
          have hm : (1 / 2 : ℝ) * Δ_ZFR * u₀ ≤ (1 / 2 : ℝ) * (1 - σ_j) * u₀ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1_sub_σ_ge (by norm_num)) hu₀_pos.le
          exact hgain.trans hm
        have hexp_pow : Real.exp (-(((A_Carl + 6 : ℕ) : ℝ) * Real.log u₀)) =
            (u₀ ^ (A_Carl + 6))⁻¹ := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hu₀_pos]
        calc T₁ ^ (4 * (1 - σ_j)) * Real.exp (u₀ * σ_j)
            ≤ Real.exp ((u₀ / 2) * (1 - σ_j)) * Real.exp (u₀ * σ_j) :=
              mul_le_mul_of_nonneg_right hT4 (Real.exp_pos _).le
          _ = Real.exp (u₀ + (-((1 / 2 : ℝ) * (1 - σ_j) * u₀))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (u₀ + (-(((A_Carl + 6 : ℕ) : ℝ) * Real.log u₀))) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp u₀ * Real.exp (-(((A_Carl + 6 : ℕ) : ℝ) * Real.log u₀)) :=
              Real.exp_add _ _
          _ = Real.exp u₀ / u₀ ^ (A_Carl + 6) := by
              rw [hexp_pow, div_eq_mul_inv]
      have hlogT₁_pow : (Real.log T₁) ^ A_Carl ≤ u₀ ^ A_Carl := by
        have hl : Real.log T₁ ≤ u₀ := by
          rw [← Real.log_exp u₀]
          exact Real.log_le_log hT₁_pos hT₁_le_y
        exact pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hl A_Carl
      have hpow_cancel : u₀ ^ A_Carl / u₀ ^ (A_Carl + 6) = 1 / u₀ ^ 6 := by
        rw [pow_add]
        field_simp [hu₀_pos.ne']
      calc (∑ ρ ∈ B_j, Real.exp (u₀ * ρ.re))
          ≤ ∑ _ρ ∈ B_j, (Real.exp 1 * Real.exp (u₀ * σ_j)) := Finset.sum_le_sum hB_exp_le
        _ = (B_j.card : ℝ) * (Real.exp 1 * Real.exp (u₀ * σ_j)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_Carl * T₁ ^ (4 * (1 - σ_j)) * (Real.log T₁) ^ A_Carl) *
              (Real.exp 1 * Real.exp (u₀ * σ_j)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = C_Carl * Real.exp 1 * (Real.log T₁) ^ A_Carl *
              (T₁ ^ (4 * (1 - σ_j)) * Real.exp (u₀ * σ_j)) := by ring
        _ ≤ C_Carl * Real.exp 1 * u₀ ^ A_Carl * (Real.exp u₀ / u₀ ^ (A_Carl + 6)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hlogT₁_pow (by positivity))
              hpow_exp (by positivity) (by positivity)
        _ = C_Carl * Real.exp 1 * Real.exp u₀ * (u₀ ^ A_Carl / u₀ ^ (A_Carl + 6)) := by ring
        _ = C_Carl * Real.exp 1 * Real.exp u₀ / u₀ ^ 6 := by rw [hpow_cancel]; ring
  have hrange_le : ((⌊u₀⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * u₀ := by
    have hfl : (⌊u₀⌋₊ : ℝ) ≤ u₀ := Nat.floor_le hu₀_pos.le
    push_cast
    linarith
  calc (∑ j ∈ Finset.range (⌊u₀⌋₊ + 1), ∑ ρ ∈ S_high with idx ρ = j, Real.exp (u₀ * ρ.re))
      ≤ ∑ _j ∈ Finset.range (⌊u₀⌋₊ + 1), (C_Carl * Real.exp 1 * Real.exp u₀ / u₀ ^ 6) :=
        Finset.sum_le_sum hbucket
    _ = ((⌊u₀⌋₊ + 1 : ℕ) : ℝ) * (C_Carl * Real.exp 1 * Real.exp u₀ / u₀ ^ 6) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * u₀) * (C_Carl * Real.exp 1 * Real.exp u₀ / u₀ ^ 6) :=
        mul_le_mul_of_nonneg_right hrange_le (by positivity)
    _ = 2 * C_Carl * Real.exp 1 * Real.exp u₀ / u₀ ^ 5 := by
        field_simp [hu₀_pos.ne']

private lemma eventually_const_mul_pow_log_le_rpow (C : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, C * (Real.log y) ^ k ≤ y ^ ε := by
  by_cases hC : C ≤ 0
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have h1 : C * (Real.log y) ^ k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC (pow_nonneg (Real.log_nonneg hy) k)
    exact h1.trans (Real.rpow_nonneg (by linarith) ε)
  · push Not at hC
    let m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
    let α : ℝ := ε / (2 * (m : ℝ))
    have hα_pos : 0 < α := div_pos hε (by positivity)
    let K_c : ℝ := C * (1 / α) ^ m
    have hK_pos : 0 < K_c := by dsimp [K_c]; positivity
    let Y₀ : ℝ := max (Real.exp 1) ((max 1 K_c) ^ (2 / ε))
    filter_upwards [eventually_ge_atTop Y₀] with y hy
    have hy_e : Real.exp 1 ≤ y := (le_max_left _ _).trans hy
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy_e
    have hlog_ge1 : 1 ≤ Real.log y := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hy_e
    have hlog_le : Real.log y ≤ (1 / α) * y ^ α := by
      have h := Real.log_le_rpow_div hy_pos.le hα_pos
      linarith [show y ^ α / α = (1 / α) * y ^ α by ring]
    have hpow_m : (Real.log y) ^ k ≤ (1 / α) ^ m * y ^ (ε / 2) := by
      have hkm : (Real.log y) ^ k ≤ (Real.log y) ^ m :=
        pow_le_pow_right₀ hlog_ge1 (Nat.le_succ k)
      have hm_rpow : ((1 / α) * y ^ α) ^ m = (1 / α) ^ m * y ^ (ε / 2) := by
        rw [mul_pow, ← Real.rpow_natCast (y ^ α) m, ← Real.rpow_mul hy_pos.le]
        congr 1; dsimp [α]; field_simp [hm_pos.ne']
      exact hkm.trans ((pow_le_pow_left₀ (by linarith) hlog_le m).trans_eq hm_rpow)
    have hK_le : K_c ≤ y ^ (ε / 2) := by
      have hbase : (max 1 K_c) ^ (2 / ε) ≤ y := (le_max_right _ _).trans hy
      calc K_c ≤ max 1 K_c := le_max_right 1 K_c
        _ = ((max 1 K_c) ^ (2 / ε)) ^ (ε / 2) := by
            rw [← Real.rpow_mul (by positivity),
              show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one]
        _ ≤ y ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
    calc C * (Real.log y) ^ k
        ≤ C * ((1 / α) ^ m * y ^ (ε / 2)) := mul_le_mul_of_nonneg_left hpow_m hC.le
      _ = K_c * y ^ (ε / 2) := by dsimp [K_c]; ring
      _ ≤ y ^ (ε / 2) * y ^ (ε / 2) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = y ^ ε := by rw [← Real.rpow_add hy_pos]; congr 1; ring

/-!
## 6. Proof of Hoheisel's Short-Interval Prime Theorem (`hoheisel_short_interval_primes`)
-/

/-- **Hoheisel's Short-Interval Prime Theorem (1930):**
There exists `τ₀ ∈ (0, 1)` such that for all sufficiently large `y : ℝ`, the interval
`(y, y + y ^ τ₀]` contains at least one prime number. -/
theorem hoheisel_short_interval_primes : ShortIntervalPrimeHypothesis := by
  obtain ⟨c_ZFR, T_ZFR, hc_ZFR, hT_ZFR_ge20, hZFR_all⟩ := exists_uniform_zfr_all_heights
  obtain ⟨C_Carl, A_Carl, hC_Carl, hCarl⟩ := carlson_zero_density
  obtain ⟨C_cut, hC_cut, hhor_cut⟩ := exists_horizontal_cut_logDeriv_bound
  obtain ⟨C_vert, hC_vert, hvert_cut⟩ := exists_vertical_half_line_logDeriv_bound
  obtain ⟨C_pole, hC_pole, hpole⟩ := exists_neg_re_logDeriv_riemannZeta_pole_bound
  let δ₀ : ℝ := min (1 / 16 : ℝ) (c_ZFR / (12 * ((A_Carl : ℝ) + 6)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le16 : δ₀ ≤ 1 / 16 := min_le_left _ _
  have hδ₀_zfr : 12 * δ₀ * ((A_Carl : ℝ) + 6) ≤ c_ZFR := by
    have h1 : δ₀ ≤ c_ZFR / (12 * ((A_Carl : ℝ) + 6)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * ((A_Carl : ℝ) + 6))).mp h1
    linarith only [h2]
  let τ₀ : ℝ := 1 - δ₀
  have hτ₀_pos : 0 < τ₀ := by dsimp [τ₀]; linarith only [hδ₀_le16]
  have hτ₀_lt1 : τ₀ < 1 := by dsimp [τ₀]; linarith only [hδ₀_pos]
  refine ⟨τ₀, hτ₀_pos, hτ₀_lt1, ?_⟩
  -- Thresholds for `y` and the 5 asymptotic `o(y)` error terms
  let U_min : ℝ :=
    max (max 20 (C_pole + 1))
      (max ((2 / (3 * δ₀)) ^ 2 + 1) ((25600 * C_Carl * Real.exp 1) + 1))
  let Y_base : ℝ :=
    max (Real.exp U_min)
      (max ((2 : ℝ) ^ (1 / δ₀))
        (max ((max 40 T_ZFR) ^ (2 / (3 * δ₀))) ((2 : ℝ) ^ (32 : ℝ))))
  filter_upwards [eventually_ge_atTop Y_base,
    eventually_const_mul_pow_log_le_rpow 24576000 1 (by positivity : 0 < δ₀ / 2),
    eventually_const_mul_pow_log_le_rpow (10 * 256 * 4096 * C_cut) 2 (by positivity : 0 < 2 * δ₀),
    eventually_const_mul_pow_log_le_rpow (320 * C_vert * Real.exp (2 / (3 * δ₀))) 3
      (by norm_num : (0 : ℝ) < 5 / 16),
    eventually_const_mul_pow_log_le_rpow 64000 1 (by norm_num : (0 : ℝ) < 9 / 32),
    eventually_const_mul_pow_log_le_rpow 640 1 (by norm_num : (0 : ℝ) < 7 / 16)] with
    y hy_base herr_tail herr_cut herr_vert herr_lowz herr_pp
  have hexp_U : Real.exp U_min ≤ y := (le_max_left _ _).trans hy_base
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hexp_U
  set u₀ : ℝ := Real.log y
  have hexp_u₀ : Real.exp u₀ = y := Real.exp_log hy_pos
  have hu₀_ge_U : U_min ≤ u₀ := by
    dsimp [u₀]
    rw [← Real.log_exp U_min]
    exact Real.log_le_log (Real.exp_pos _) hexp_U
  have hu₀_ge20 : 20 ≤ u₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hu₀_ge_U
  have hu₀_pos : 0 < u₀ := by linarith only [hu₀_ge20]
  have hy_ge1 : 1 ≤ y := by
    rw [← hexp_u₀]; exact Real.one_le_exp hu₀_pos.le
  set h : ℝ := y ^ τ₀
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hy_pos τ₀
  have hh_div_y : h / y = y ^ (-δ₀) := by
    dsimp [h, τ₀]
    rw [← Real.rpow_sub_one hy_pos.ne']
    congr 1; ring
  have hy_negδ : y ^ (-δ₀) ≤ 1 / 2 := by
    have h2y : (2 : ℝ) ^ (1 / δ₀) ≤ y :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hy_base
    have hpow : (2 : ℝ) ≤ y ^ δ₀ := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ₀)) ^ δ₀ := by
            rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hδ₀_pos.ne', Real.rpow_one]
        _ ≤ y ^ δ₀ := Real.rpow_le_rpow (by positivity) h2y hδ₀_pos.le
    rw [Real.rpow_neg hy_pos.le, ← one_div]
    exact one_div_le_one_div_of_le zero_lt_two hpow
  -- Smoothing width `η = (1 / 4) * log (1 + h / y)`
  set η : ℝ := (1 / 4 : ℝ) * Real.log (1 + h / y)
  have hu₀_add_4η : u₀ + 4 * η = Real.log (y + h) := by
    dsimp [u₀, η]
    have hmul : y * (1 + h / y) = y + h := by field_simp [hy_pos.ne']
    rw [← hmul, Real.log_mul hy_pos.ne' (by positivity)]
    ring
  have hexp_u₀_4η : Real.exp (u₀ + 4 * η) = y + h := by
    rw [hu₀_add_4η, Real.exp_log (by positivity)]
  have hη_hi : η ≤ (1 / 4 : ℝ) * y ^ (-δ₀) := by
    dsimp [η]
    rw [hh_div_y]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + y ^ (-δ₀))
    linarith only [h1]
  have hη_lo : (1 / 8 : ℝ) * y ^ (-δ₀) ≤ η := by
    dsimp [η]
    rw [hh_div_y]
    set x : ℝ := y ^ (-δ₀)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hy_pos (-δ₀)
    have hx_half : x ≤ 1 / 2 := hy_negδ
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith only [hx_pos] : 0 < 1 + x))
    rw [Real.log_inv] at hinv
    have hfrac : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      have h1x_pos : 0 < 1 + x := by linarith only [hx_pos]
      have h1 : (x / 2 + (1 + x)⁻¹) * (2 * (1 + x)) ≤ 1 * (2 * (1 + x)) := by
        have heq : (x / 2 + (1 + x)⁻¹) * (2 * (1 + x)) = x * (1 + x) + 2 := by
          field_simp [h1x_pos.ne']
        rw [heq]
        nlinarith only [hx_pos, hx_half]
      linarith only [le_of_mul_le_mul_right h1 (by positivity : 0 < 2 * (1 + x))]
    linarith only [hinv, hfrac]
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη_lo
  have hη4 : η ≤ 1 / 4 := hη_hi.trans (by linarith only [hy_negδ])
  have hinv_η : 1 / η ≤ 8 * y ^ δ₀ := by
    rw [div_le_iff₀ hη0]
    have hm := mul_le_mul_of_nonneg_left hη_lo (by positivity : (0 : ℝ) ≤ 8 * y ^ δ₀)
    have hc : (8 * y ^ δ₀) * ((1 / 8 : ℝ) * y ^ (-δ₀)) = 1 := by
      calc (8 * y ^ δ₀) * ((1 / 8 : ℝ) * y ^ (-δ₀)) = y ^ δ₀ * y ^ (-δ₀) := by ring
        _ = y ^ (δ₀ + -δ₀) := (Real.rpow_add hy_pos δ₀ (-δ₀)).symm
        _ = 1 := by simp
    linarith only [hm, hc]
  have hinv_η4 : 1 / η ^ 4 ≤ 4096 * y ^ (4 * δ₀) := by
    have hp := pow_le_pow_left₀ (by positivity) hinv_η 4
    have hlhs : (1 / η) ^ 4 = 1 / η ^ 4 := one_div_pow η 4
    have hrhs : (8 * y ^ δ₀) ^ 4 = 4096 * y ^ (4 * δ₀) := by
      rw [mul_pow, ← Real.rpow_natCast (y ^ δ₀) 4, ← Real.rpow_mul hy_pos.le]
      norm_num; ring_nf
    rwa [hlhs, hrhs] at hp
  -- Right vertical abscissa `σ₁ = 1 + 1 / u₀`
  set σ₁ : ℝ := 1 + 1 / u₀
  have hσ₁_gt1 : 1 < σ₁ := by dsimp [σ₁]; linarith only [div_pos zero_lt_one hu₀_pos]
  have hσ₁_hi32 : σ₁ ≤ 3 / 2 := by
    dsimp [σ₁]
    have h1 : 1 / u₀ ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hu₀_ge20
    linarith only [h1]
  have hexp_u₀_σ₁ : Real.exp (u₀ * σ₁) ≤ 3 * y := by
    have hmul : u₀ * σ₁ = u₀ + 1 := by dsimp [σ₁]; field_simp [hu₀_pos.ne']
    rw [hmul, Real.exp_add, hexp_u₀]
    linarith only [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hy_pos.le]
  have hLD_σ₁ : (-logDeriv riemannZeta (σ₁ : ℂ)).re ≤ 2 * u₀ := by
    have hd_pos : 0 < 1 / u₀ := by positivity
    have hd_half : 1 / u₀ ≤ 1 / 2 :=
      (one_div_le_one_div_of_le (by norm_num) hu₀_ge20).trans (by norm_num)
    have hp := hpole (1 / u₀) hd_pos hd_half
    rw [one_div_one_div] at hp
    have hCp : C_pole + 1 ≤ u₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hu₀_ge_U
    change (-logDeriv riemannZeta (((1 + 1 / u₀ : ℝ) : ℂ))).re ≤ 2 * u₀
    simp only [Complex.neg_re] at hp ⊢
    linarith only [hp, hCp]
  -- Truncation height `T = y ^ ((3 / 2) * δ₀)` and horizontal/vertical cuts `T₁`, `σ_half`
  set T : ℝ := y ^ ((3 / 2 : ℝ) * δ₀)
  have hT_ge_max : max 40 T_ZFR ≤ T := by
    have hbase : (max 40 T_ZFR) ^ (2 / (3 * δ₀)) ≤ y :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy_base
    calc max 40 T_ZFR
        = ((max 40 T_ZFR) ^ (2 / (3 * δ₀))) ^ ((3 / 2 : ℝ) * δ₀) := by
          rw [← Real.rpow_mul (by positivity),
            show (2 / (3 * δ₀)) * ((3 / 2 : ℝ) * δ₀) = 1 by field_simp [hδ₀_pos.ne'],
            Real.rpow_one]
      _ ≤ y ^ ((3 / 2 : ℝ) * δ₀) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
  have hT_ge40 : 40 ≤ T := (le_max_left _ _).trans hT_ge_max
  have hT_ge20 : 20 ≤ T := by linarith only [hT_ge40]
  have hT_pos : 0 < T := by linarith only [hT_ge20]
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith only [hT_ge20])
  have hT_ge_ZFR : T_ZFR ≤ T := (le_max_right _ _).trans hT_ge_max
  have hlogT_eq : Real.log T = (3 / 2 : ℝ) * δ₀ * u₀ := by
    dsimp [T, u₀]
    rw [Real.log_rpow hy_pos]
  have hlogT_le_u₀ : Real.log T ≤ u₀ := by
    rw [hlogT_eq]
    nlinarith only [hδ₀_le16, hu₀_pos]
  have h2T_le_y18 : 2 * T ≤ y ^ (1 / 8 : ℝ) := by
    have h2_le_y32 : (2 : ℝ) ≤ y ^ (1 / 32 : ℝ) := by
      have hb : (2 : ℝ) ^ (32 : ℝ) ≤ y :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy_base
      calc (2 : ℝ) = ((2 : ℝ) ^ (32 : ℝ)) ^ (1 / 32 : ℝ) := by
            rw [← Real.rpow_mul zero_le_two]; norm_num
        _ ≤ y ^ (1 / 32 : ℝ) := Real.rpow_le_rpow (by positivity) hb (by norm_num)
    have hT_le : T ≤ y ^ (3 / 32 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hy_ge1 (by linarith only [hδ₀_le16])
    calc 2 * T ≤ y ^ (1 / 32 : ℝ) * y ^ (3 / 32 : ℝ) :=
          mul_le_mul h2_le_y32 hT_le (by positivity) (by positivity)
      _ = y ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hy_pos]; norm_num
  obtain ⟨T₁, hT₁_mem, havoid_hor, hcut_bound⟩ := hhor_cut T hT_ge20
  obtain ⟨σ_half, hσ_mem, havoid_vert_T1, hvert_bound_T1⟩ := hvert_cut T hT_ge20
  have hT₁_ge20 : 20 ≤ T₁ := hT_ge20.trans hT₁_mem.1
  have hT₁_pos : 0 < T₁ := by linarith only [hT₁_ge20]
  have hB_vert_nn : 0 ≤ C_vert * T * (Real.log T) ^ 3 :=
    mul_nonneg (mul_nonneg hC_vert.le hT_pos.le) (pow_nonneg hlogT_nn 3)
  have hT₁_ge_ZFR : T_ZFR ≤ T₁ := hT_ge_ZFR.trans hT₁_mem.1
  have hT₁_le_2T : T₁ ≤ 2 * T := by linarith only [hT₁_mem.2, hT_ge20]
  have hT₁_le_y18 : T₁ ≤ y ^ (1 / 8 : ℝ) := hT₁_le_2T.trans h2T_le_y18
  have hy18_le_y : y ^ (1 / 8 : ℝ) ≤ y := by
    calc y ^ (1 / 8 : ℝ) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy_ge1 (by norm_num)
      _ = y := Real.rpow_one y
  have hT₁_le_y : T₁ ≤ y := hT₁_le_y18.trans hy18_le_y
  have hT₁_p20_le_y : T₁ + 20 ≤ y := by
    have h1 : T₁ + 20 ≤ 2 * T := by linarith only [hT₁_mem.2, hT_ge40]
    exact h1.trans (h2T_le_y18.trans hy18_le_y)
  have hlog_T₁20_le : Real.log (T₁ + 20) ≤ u₀ :=
    Real.log_le_log (by linarith only [hT₁_pos]) hT₁_p20_le_y
  have hσ_lt1 : σ_half < 1 := by
    have hlogT_gt2 : (2 : ℝ) < Real.log T := by
      have h16 : (2 : ℝ) ^ 4 < T := by norm_num; linarith only [hT_ge20]
      have hl := Real.log_lt_log (by positivity) h16
      rw [Real.log_pow] at hl; push_cast at hl
      linarith only [hl, Real.log_two_gt_d9]
    have h1 : 1 / Real.log T < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hlogT_gt2
    linarith only [hσ_mem.2, h1]
  -- Contour decomposition on `[σ_half, σ₁] × [-T₁, T₁]`
  obtain ⟨S_high, hS_high, hcontour⟩ :=
    trunc_right_line_sub_pole_le (B_cut := C_cut * (Real.log T) ^ 2)
      (B_vert := C_vert * T * (Real.log T) ^ 3)
      hu₀_pos.le hη0 hη4 hσ_mem.1 hσ_lt1 hσ₁_gt1 hσ₁_hi32 hT₁_ge20
      (by positivity) hB_vert_nn havoid_hor
      (fun ρ hρ him => havoid_vert_T1 ρ hρ (him.trans hT₁_mem.2))
      hcut_bound
      (fun t ht => hvert_bound_T1 t
        ⟨by linarith only [ht.1, hT₁_mem.2], by linarith only [ht.2, hT₁_mem.2]⟩)
  -- Error 1: Right-line vertical tail `≤ (1 / 10) * y`
  have hE1 :
      ‖(((∑ n ∈ Finset.Ioc 0 ⌊y + h⌋₊,
            (Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ)) : ℝ) : ℂ)) -
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t : ℝ in (-T₁)..T₁,
              (-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) *
                K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
        (1 / 10 : ℝ) * y := by
    have hbase := norm_sum_bSpline4_sub_trunc_right_line_le u₀ hσ₁_gt1
      (hσ₁_hi32.trans (by norm_num)) hη0 hη4 hT₁_pos
    rw [hexp_u₀_4η] at hbase
    have hcoeff : 256 / (3 * Real.pi) ≤ 100 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [Real.pi_gt_three]
    have hT₁3_ge : y ^ ((9 / 2 : ℝ) * δ₀) ≤ T₁ ^ 3 := by
      have hT3 : T ^ 3 = y ^ ((9 / 2 : ℝ) * δ₀) := by
        dsimp [T]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
        congr 1; push_cast; ring
      rw [← hT3]
      exact pow_le_pow_left₀ hT_pos.le hT₁_mem.1 3
    have hpow_comb : y * y ^ (4 * δ₀) / y ^ ((9 / 2 : ℝ) * δ₀) = y * (y ^ (δ₀ / 2))⁻¹ := by
      have h1 : y ^ (4 * δ₀) / y ^ ((9 / 2 : ℝ) * δ₀) = y ^ (-(δ₀ / 2)) := by
        rw [← Real.rpow_sub hy_pos]; congr 1; ring
      rw [mul_div_assoc, h1, Real.rpow_neg hy_pos.le]
    have hu₀_rpow : 2457600 * u₀ * (y ^ (δ₀ / 2))⁻¹ ≤ 1 / 10 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hy_pos _)]
      have h1 : 24576000 * u₀ ≤ y ^ (δ₀ / 2) := by simpa only [pow_one] using herr_tail
      linarith only [h1]
    calc _ ≤ (256 / (3 * Real.pi)) * (-logDeriv riemannZeta (σ₁ : ℂ)).re *
              Real.exp (u₀ * σ₁) * (1 / η ^ 4) / T₁ ^ 3 := by
            have : (256 / (3 * Real.pi)) * (-logDeriv riemannZeta (σ₁ : ℂ)).re *
                Real.exp (u₀ * σ₁) / (η ^ 4 * T₁ ^ 3) =
                (256 / (3 * Real.pi)) * (-logDeriv riemannZeta (σ₁ : ℂ)).re *
                  Real.exp (u₀ * σ₁) * (1 / η ^ 4) / T₁ ^ 3 := by ring
            exact hbase.trans_eq this
      _ ≤ 100 * (2 * u₀) * (3 * y) * (4096 * y ^ (4 * δ₀)) / y ^ ((9 / 2 : ℝ) * δ₀) := by
          have hLD_nn : 0 ≤ (-logDeriv riemannZeta (σ₁ : ℂ)).re :=
            (norm_neg_logDeriv_riemannZeta_le_re hσ₁_gt1 0).2
          have hnum : (256 / (3 * Real.pi)) * (-logDeriv riemannZeta (σ₁ : ℂ)).re *
              Real.exp (u₀ * σ₁) * (1 / η ^ 4) ≤
              100 * (2 * u₀) * (3 * y) * (4096 * y ^ (4 * δ₀)) := by
            have hm1 : (256 / (3 * Real.pi)) * (-logDeriv riemannZeta (σ₁ : ℂ)).re ≤
                100 * (2 * u₀) := mul_le_mul hcoeff hLD_σ₁ hLD_nn (by norm_num)
            have hm2 : (256 / (3 * Real.pi)) * (-logDeriv riemannZeta (σ₁ : ℂ)).re *
                Real.exp (u₀ * σ₁) ≤ 100 * (2 * u₀) * (3 * y) :=
              mul_le_mul hm1 hexp_u₀_σ₁ (Real.exp_pos _).le (by positivity)
            exact mul_le_mul hm2 hinv_η4 (by positivity) (by positivity)
          exact div_le_div₀ (by positivity) hnum (by positivity) hT₁3_ge
      _ = (2457600 * u₀ * (y ^ (δ₀ / 2))⁻¹) * y := by
          calc 100 * (2 * u₀) * (3 * y) * (4096 * y ^ (4 * δ₀)) / y ^ ((9 / 2 : ℝ) * δ₀)
              = 2457600 * u₀ * (y * y ^ (4 * δ₀) / y ^ ((9 / 2 : ℝ) * δ₀)) := by ring
            _ = (2457600 * u₀ * (y ^ (δ₀ / 2))⁻¹) * y := by rw [hpow_comb]; ring
      _ ≤ (1 / 10 : ℝ) * y := mul_le_mul_of_nonneg_right hu₀_rpow hy_pos.le
  -- Error 2: Horizontal cuts `≤ (1 / 10) * y`
  have hE2 :
      256 * (C_cut * (Real.log T) ^ 2) * Real.exp (u₀ * σ₁) / (Real.pi * η ^ 4 * T₁ ^ 4) ≤
        (1 / 10 : ℝ) * y := by
    have hlogT2 : (Real.log T) ^ 2 ≤ u₀ ^ 2 := pow_le_pow_left₀ hlogT_nn hlogT_le_u₀ 2
    have hT₁4_ge : y ^ (6 * δ₀) ≤ T₁ ^ 4 := by
      have hT4 : T ^ 4 = y ^ (6 * δ₀) := by
        dsimp [T]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
        congr 1; push_cast; ring
      rw [← hT4]
      exact pow_le_pow_left₀ hT_pos.le hT₁_mem.1 4
    have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have hpow_comb : y * y ^ (4 * δ₀) / y ^ (6 * δ₀) = y * (y ^ (2 * δ₀))⁻¹ := by
      have h1 : y ^ (4 * δ₀) / y ^ (6 * δ₀) = y ^ (-(2 * δ₀)) := by
        rw [← Real.rpow_sub hy_pos]; congr 1; ring
      rw [mul_div_assoc, h1, Real.rpow_neg hy_pos.le]
    have hu₀_rpow : (256 * 4096 * C_cut) * u₀ ^ 2 * (y ^ (2 * δ₀))⁻¹ ≤ 1 / 10 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hy_pos _)]
      dsimp [u₀]; linarith only [herr_cut]
    calc 256 * (C_cut * (Real.log T) ^ 2) * Real.exp (u₀ * σ₁) / (Real.pi * η ^ 4 * T₁ ^ 4)
        = (256 * C_cut * (Real.log T) ^ 2 * Real.exp (u₀ * σ₁) * (1 / η ^ 4)) /
            (Real.pi * T₁ ^ 4) := by field_simp [hη0.ne']
      _ ≤ (256 * C_cut * u₀ ^ 2 * (3 * y) * (4096 * y ^ (4 * δ₀))) / (3 * y ^ (6 * δ₀)) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity)
            (mul_le_mul hpi3 hT₁4_ge (by positivity) (by positivity))
          refine mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hlogT2 (by positivity))
              hexp_u₀_σ₁ (Real.exp_pos _).le (by positivity))
            hinv_η4 (by positivity) (by positivity)
      _ = ((256 * 4096 * C_cut) * u₀ ^ 2 * (y ^ (2 * δ₀))⁻¹) * y := by
          calc (256 * C_cut * u₀ ^ 2 * (3 * y) * (4096 * y ^ (4 * δ₀))) / (3 * y ^ (6 * δ₀))
              = (256 * 4096 * C_cut) * u₀ ^ 2 * (y * y ^ (4 * δ₀) / y ^ (6 * δ₀)) := by
                field_simp
            _ = ((256 * 4096 * C_cut) * u₀ ^ 2 * (y ^ (2 * δ₀))⁻¹) * y := by
                rw [hpow_comb]; ring
      _ ≤ (1 / 10 : ℝ) * y := mul_le_mul_of_nonneg_right hu₀_rpow hy_pos.le
  -- Error 3: Left vertical half-line `≤ (1 / 10) * y`
  have hE3 :
      16 * T₁ * (C_vert * T * (Real.log T) ^ 3) * Real.exp (u₀ * σ_half) / Real.pi ≤
        (1 / 10 : ℝ) * y := by
    have hlogT3 : (Real.log T) ^ 3 ≤ u₀ ^ 3 := pow_le_pow_left₀ hlogT_nn hlogT_le_u₀ 3
    have hexp_half : Real.exp (u₀ * σ_half) ≤ Real.exp (2 / (3 * δ₀)) * y ^ (1 / 2 : ℝ) := by
      have hmul : u₀ * σ_half ≤ (1 / 2 : ℝ) * u₀ + 2 / (3 * δ₀) := by
        calc u₀ * σ_half ≤ u₀ * (1 / 2 + 1 / Real.log T) :=
              mul_le_mul_of_nonneg_left hσ_mem.2 hu₀_pos.le
          _ = (1 / 2 : ℝ) * u₀ + u₀ / ((3 / 2 : ℝ) * δ₀ * u₀) := by rw [hlogT_eq]; ring
          _ = (1 / 2 : ℝ) * u₀ + 2 / (3 * δ₀) := by
              congr 1; field_simp [hu₀_pos.ne', hδ₀_pos.ne']
      calc Real.exp (u₀ * σ_half)
          ≤ Real.exp ((1 / 2 : ℝ) * u₀ + 2 / (3 * δ₀)) := Real.exp_le_exp.mpr hmul
        _ = Real.exp (2 / (3 * δ₀)) * Real.exp ((1 / 2 : ℝ) * u₀) := by
            rw [Real.exp_add, mul_comm]
        _ = Real.exp (2 / (3 * δ₀)) * y ^ (1 / 2 : ℝ) := by
            congr 1; rw [Real.rpow_def_of_pos hy_pos, mul_comm]
    have hT2_le : T ^ 2 ≤ y ^ (3 / 16 : ℝ) := by
      have hT2 : T ^ 2 = y ^ (3 * δ₀) := by
        dsimp [T]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
        congr 1; push_cast; ring
      rw [hT2]
      exact Real.rpow_le_rpow_of_exponent_le hy_ge1 (by linarith only [hδ₀_le16])
    have hy11 : y ^ (3 / 16 : ℝ) * y ^ (1 / 2 : ℝ) = y * (y ^ (5 / 16 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hy_pos, show (3 / 16 : ℝ) + 1 / 2 = 1 + -(5 / 16 : ℝ) by norm_num,
        Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_neg hy_pos.le]
    have hu₀_rpow :
        (32 * C_vert * Real.exp (2 / (3 * δ₀))) * u₀ ^ 3 * (y ^ (5 / 16 : ℝ))⁻¹ ≤ 1 / 10 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hy_pos _)]
      dsimp [u₀]; linarith only [herr_vert]
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
    calc 16 * T₁ * (C_vert * T * (Real.log T) ^ 3) * Real.exp (u₀ * σ_half) / Real.pi
        ≤ 16 * T₁ * (C_vert * T * (Real.log T) ^ 3) * Real.exp (u₀ * σ_half) :=
          div_le_self
            (mul_nonneg (mul_nonneg (by positivity) hB_vert_nn) (Real.exp_pos _).le) hpi1
      _ ≤ 16 * (2 * T) * (C_vert * T * u₀ ^ 3) *
            (Real.exp (2 / (3 * δ₀)) * y ^ (1 / 2 : ℝ)) := by
          refine mul_le_mul
            (mul_le_mul (by linarith only [hT₁_le_2T])
              (mul_le_mul_of_nonneg_left hlogT3 (by positivity))
              hB_vert_nn (by positivity))
            hexp_half (Real.exp_pos _).le (by positivity)
      _ = (32 * C_vert * Real.exp (2 / (3 * δ₀))) * u₀ ^ 3 * (T ^ 2 * y ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (32 * C_vert * Real.exp (2 / (3 * δ₀))) * u₀ ^ 3 *
            (y ^ (3 / 16 : ℝ) * y ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hT2_le (by positivity)) (by positivity)
      _ = ((32 * C_vert * Real.exp (2 / (3 * δ₀))) * u₀ ^ 3 * (y ^ (5 / 16 : ℝ))⁻¹) * y := by
          rw [hy11]; ring
      _ ≤ (1 / 10 : ℝ) * y := mul_le_mul_of_nonneg_right hu₀_rpow hy_pos.le
  -- Error 4: Low-`re` + High-`re` zero sums `≤ (1 / 10) * y`
  have hE4 :
      1600 * T₁ * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8)) +
        320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_high, Real.exp (u₀ * ρ.re)) ≤
        (1 / 10 : ℝ) * y := by
    -- Part 4a: Low-`re` zeros `≤ (1 / 20) * y`
    have h4a : 1600 * T₁ * Real.log (T₁ + 20) * Real.exp (u₀ * (5 / 8)) ≤ (1 / 20 : ℝ) * y := by
      have hexp58 : Real.exp (u₀ * (5 / 8)) = y ^ (5 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hy_pos]
      have hT_le32 : T ≤ y ^ (3 / 32 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hy_ge1 (by linarith only [hδ₀_le16])
      have hy23 : y ^ (3 / 32 : ℝ) * y ^ (5 / 8 : ℝ) = y * (y ^ (9 / 32 : ℝ))⁻¹ := by
        rw [← Real.rpow_add hy_pos, show (3 / 32 : ℝ) + 5 / 8 = 1 + -(9 / 32 : ℝ) by norm_num,
          Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_neg hy_pos.le]
      have hu₀_rpow : 3200 * u₀ * (y ^ (9 / 32 : ℝ))⁻¹ ≤ 1 / 20 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hy_pos _)]
        have h1 : 64000 * u₀ ≤ y ^ (9 / 32 : ℝ) := by simpa only [pow_one] using herr_lowz
        linarith only [h1]
      rw [hexp58]
      calc 1600 * T₁ * Real.log (T₁ + 20) * y ^ (5 / 8 : ℝ)
          ≤ 1600 * (2 * y ^ (3 / 32 : ℝ)) * u₀ * y ^ (5 / 8 : ℝ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith only [hT₁_le_2T, hT_le32]) hlog_T₁20_le
                (Real.log_nonneg (by linarith only [hT₁_pos])) (by positivity))
              (by positivity)
        _ = 3200 * u₀ * (y ^ (3 / 32 : ℝ) * y ^ (5 / 8 : ℝ)) := by ring
        _ = (3200 * u₀ * (y ^ (9 / 32 : ℝ))⁻¹) * y := by rw [hy23]; ring
        _ ≤ (1 / 20 : ℝ) * y := mul_le_mul_of_nonneg_right hu₀_rpow hy_pos.le
    -- Part 4b: High-`re` zeros via Carlson + Littlewood ZFR `≤ (1 / 20) * y`
    have h4b : 320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_high, Real.exp (u₀ * ρ.re)) ≤
        (1 / 20 : ℝ) * y := by
      have hT₁_pow4 : T₁ ^ (4 : ℕ) ≤ Real.exp (u₀ / 2) := by
        calc T₁ ^ (4 : ℕ) ≤ (y ^ (1 / 8 : ℝ)) ^ (4 : ℕ) :=
              pow_le_pow_left₀ hT₁_pos.le hT₁_le_y18 4
          _ = y ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
          _ = Real.exp (u₀ / 2) := by rw [Real.rpow_def_of_pos hy_pos]; congr 1; ring
      have hgain : ((A_Carl + 6 : ℕ) : ℝ) * Real.log u₀ ≤
          (1 / 2 : ℝ) * (c_ZFR * Real.log (Real.log T₁) / Real.log T₁) * u₀ := by
        have hT₁_le_T2 : T₁ ≤ T ^ 2 := by nlinarith only [hT₁_mem.2, hT_ge20]
        have hlogT₁_hi : Real.log T₁ ≤ 3 * δ₀ * u₀ := by
          have hl := Real.log_le_log hT₁_pos hT₁_le_T2
          rw [Real.log_pow, hlogT_eq] at hl
          push_cast at hl
          linarith only [hl]
        have hlogT₁_lo : u₀ ^ (1 / 2 : ℝ) ≤ Real.log T₁ := by
          have hu_sq : (2 / (3 * δ₀)) ^ 2 ≤ u₀ := by
            have h0 : (2 / (3 * δ₀)) ^ 2 + 1 ≤ u₀ :=
              ((le_max_left _ _).trans (le_max_right _ _)).trans hu₀_ge_U
            linarith only [h0]
          have hsqrt : 2 / (3 * δ₀) ≤ u₀ ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : 0 ≤ 2 / (3 * δ₀))]
            exact Real.sqrt_le_sqrt hu_sq
          have hu_split : u₀ ^ (1 / 2 : ℝ) * u₀ ^ (1 / 2 : ℝ) = u₀ := by
            rw [← Real.rpow_add hu₀_pos]; norm_num
          have h1 : u₀ ^ (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * δ₀ * u₀ := by
            have hm := mul_le_mul_of_nonneg_right hsqrt
              (by positivity : 0 ≤ (3 / 2 : ℝ) * δ₀ * u₀ ^ (1 / 2 : ℝ))
            have hc : (2 / (3 * δ₀)) * ((3 / 2 : ℝ) * δ₀ * u₀ ^ (1 / 2 : ℝ)) =
                u₀ ^ (1 / 2 : ℝ) := by field_simp [hδ₀_pos.ne']
            have hr : u₀ ^ (1 / 2 : ℝ) * ((3 / 2 : ℝ) * δ₀ * u₀ ^ (1 / 2 : ℝ)) =
                (3 / 2 : ℝ) * δ₀ * u₀ := by
              calc u₀ ^ (1 / 2 : ℝ) * ((3 / 2 : ℝ) * δ₀ * u₀ ^ (1 / 2 : ℝ))
                  = (3 / 2 : ℝ) * δ₀ * (u₀ ^ (1 / 2 : ℝ) * u₀ ^ (1 / 2 : ℝ)) := by ring
                _ = (3 / 2 : ℝ) * δ₀ * u₀ := by rw [hu_split]
            linarith only [hm, hc, hr]
          exact h1.trans (hlogT_eq ▸ Real.log_le_log hT_pos hT₁_mem.1)
        have hloglog_lo : (1 / 2 : ℝ) * Real.log u₀ ≤ Real.log (Real.log T₁) := by
          have hl := Real.log_le_log (Real.rpow_pos_of_pos hu₀_pos _) hlogT₁_lo
          rwa [Real.log_rpow hu₀_pos] at hl
        have hlogT₁_pos : 0 < Real.log T₁ :=
          lt_of_lt_of_le (Real.rpow_pos_of_pos hu₀_pos _) hlogT₁_lo
        have hlog_u₀_nn : 0 ≤ Real.log u₀ := Real.log_nonneg (by linarith only [hu₀_ge20])
        have hlogT₁_ge1 : 1 ≤ Real.log T₁ :=
          (Real.one_le_rpow (by linarith only [hu₀_ge20]) (by norm_num)).trans hlogT₁_lo
        have hdiv : ((1 / 2 : ℝ) * Real.log u₀) / (3 * δ₀ * u₀) ≤
            Real.log (Real.log T₁) / Real.log T₁ :=
          div_le_div₀ (Real.log_nonneg hlogT₁_ge1) hloglog_lo hlogT₁_pos hlogT₁_hi
        have hcoeff : ((A_Carl + 6 : ℕ) : ℝ) ≤ c_ZFR / (12 * δ₀) := by
          rw [le_div_iff₀ (by positivity)]
          push_cast; linarith only [hδ₀_zfr]
        calc ((A_Carl + 6 : ℕ) : ℝ) * Real.log u₀
            ≤ (c_ZFR / (12 * δ₀)) * Real.log u₀ :=
              mul_le_mul_of_nonneg_right hcoeff hlog_u₀_nn
          _ = (1 / 2 : ℝ) * c_ZFR * (((1 / 2 : ℝ) * Real.log u₀) / (3 * δ₀ * u₀)) * u₀ := by
              refine mul_right_cancel₀ (by positivity : 12 * δ₀ * u₀ ≠ 0) ?_
              have h1 : ((c_ZFR / (12 * δ₀)) * Real.log u₀) * (12 * δ₀ * u₀) =
                  ((c_ZFR / (12 * δ₀)) * (12 * δ₀)) * (Real.log u₀ * u₀) := by ring
              have h2 : ((1 / 2 : ℝ) * c_ZFR * (((1 / 2 : ℝ) * Real.log u₀) / (3 * δ₀ * u₀)) * u₀) *
                    (12 * δ₀ * u₀) =
                  ((((1 / 2 : ℝ) * Real.log u₀) / (3 * δ₀ * u₀)) * (3 * δ₀ * u₀)) *
                    (2 * c_ZFR * u₀) := by ring
              rw [h1, h2, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
              ring
          _ ≤ (1 / 2 : ℝ) * c_ZFR * (Real.log (Real.log T₁) / Real.log T₁) * u₀ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdiv (by positivity)) hu₀_pos.le
          _ = (1 / 2 : ℝ) * (c_ZFR * Real.log (Real.log T₁) / Real.log T₁) * u₀ := by ring
      have hcarl_sum := carlson_zfr_high_zeros_sum_le hC_Carl
        (by linarith only [hu₀_ge20]) (by linarith only [hT₁_ge20])
        (by rwa [hexp_u₀]) hT₁_pow4
        (fun σ h1 h2 => hCarl σ T₁ h1 h2 (by linarith only [hT₁_ge20]))
        (hZFR_all T₁ hT₁_ge_ZFR) hgain S_high hS_high
      rw [hexp_u₀] at hcarl_sum
      have hu₀4 : 25600 * C_Carl * Real.exp 1 ≤ u₀ ^ 4 := by
        have h1 : 25600 * C_Carl * Real.exp 1 ≤ u₀ := by
          have h0 : 25600 * C_Carl * Real.exp 1 + 1 ≤ u₀ :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans hu₀_ge_U
          linarith only [h0]
        have h2 : u₀ ≤ u₀ ^ 4 := by
          calc u₀ = u₀ ^ 1 := (pow_one u₀).symm
            _ ≤ u₀ ^ 4 := pow_le_pow_right₀ (by linarith only [hu₀_ge20]) (by omega)
        exact h1.trans h2
      have hdiv20 : 640 * C_Carl * Real.exp 1 / u₀ ^ 4 ≤ 1 / 20 := by
        have hCe_pos : 0 < C_Carl * Real.exp 1 := by positivity
        rw [div_le_iff₀ (by positivity)]
        linarith only [hu₀4, hCe_pos]
      calc 320 * Real.log (T₁ + 20) * (∑ ρ ∈ S_high, Real.exp (u₀ * ρ.re))
          ≤ 320 * u₀ * (2 * C_Carl * Real.exp 1 * y / u₀ ^ 5) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hlog_T₁20_le (by norm_num))
              hcarl_sum
              (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
              (by positivity)
        _ = (640 * C_Carl * Real.exp 1 / u₀ ^ 4) * y := by
            field_simp [hu₀_pos.ne']; norm_num
        _ ≤ (1 / 20 : ℝ) * y := mul_le_mul_of_nonneg_right hdiv20 hy_pos.le
    linarith only [h4a, h4b]
  -- Error 5: Non-prime powers `n = p^k` (`k ≥ 2`) in `(0, y + h]` contribute `≤ (1 / 10) * y`
  have hE5 :
      (∑ n ∈ (Finset.Ioc 0 ⌊y + h⌋₊).filter (fun n => ¬ n.Prime),
        (Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ))) ≤
        (1 / 10 : ℝ) * y := by
    have hh_le_y : h ≤ y := by
      calc h = y ^ τ₀ := rfl
        _ ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy_ge1 hτ₀_lt1.le
        _ = y := Real.rpow_one y
    have hy_ge2 : 2 ≤ y := by
      linarith only [hu₀_ge20, Real.add_one_le_exp u₀, hexp_u₀]
    have hyh_le_2y : y + h ≤ 2 * y := by linarith only [hh_le_y]
    have h2y_le_sq : 2 * y ≤ y ^ 2 := by nlinarith only [hy_ge2]
    have hpsi_theta :
        (∑ n ∈ (Finset.Ioc 0 ⌊y + h⌋₊).filter (fun n => ¬ n.Prime), Λ n) ≤
          8 * u₀ * y ^ (1 / 2 : ℝ) := by
      rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime (y + h)]
      have h1 := Chebyshev.psi_sub_theta_le (x := y + h) (by linarith only [hy_ge2, hh_pos])
      have hsqrt : Real.sqrt (y + h) ≤ 2 * y ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc Real.sqrt (y + h) ≤ Real.sqrt (4 * y) :=
              Real.sqrt_le_sqrt (by linarith only [hyh_le_2y, hy_pos])
          _ = Real.sqrt 4 * Real.sqrt y := Real.sqrt_mul (by norm_num) y
          _ = 2 * Real.sqrt y := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hlog_yh : Real.log (y + h) ≤ 2 * u₀ := by
        have hl := Real.log_le_log (by positivity) (hyh_le_2y.trans h2y_le_sq)
        rw [Real.log_pow] at hl; push_cast at hl; exact hl
      calc ψ (y + h) - θ (y + h)
          ≤ 2 * Real.sqrt (y + h) * Real.log (y + h) := h1
        _ ≤ 2 * (2 * y ^ (1 / 2 : ℝ)) * (2 * u₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrt zero_le_two) hlog_yh
              (Real.log_nonneg (by linarith only [hy_ge1, hh_pos])) (by positivity)
        _ = 8 * u₀ * y ^ (1 / 2 : ℝ) := by ring
    have h1η_16 : 1 / η ≤ 8 * y ^ (1 / 16 : ℝ) :=
      hinv_η.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy_ge1 hδ₀_le16) (by norm_num))
    have hy916 : y ^ (1 / 16 : ℝ) * y ^ (1 / 2 : ℝ) = y * (y ^ (7 / 16 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hy_pos, show (1 / 16 : ℝ) + 1 / 2 = 1 + -(7 / 16 : ℝ) by norm_num,
        Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_neg hy_pos.le]
    have hu₀_rpow : 64 * u₀ * (y ^ (7 / 16 : ℝ))⁻¹ ≤ 1 / 10 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hy_pos _)]
      have h1 : 640 * u₀ ≤ y ^ (7 / 16 : ℝ) := by simpa only [pow_one] using herr_pp
      linarith only [h1]
    calc (∑ n ∈ (Finset.Ioc 0 ⌊y + h⌋₊).filter (fun n => ¬ n.Prime),
            (Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ)))
        ≤ ∑ n ∈ (Finset.Ioc 0 ⌊y + h⌋₊).filter (fun n => ¬ n.Prime),
            (Λ n) * (1 / η) := by
          refine Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (bSpline4_bounds hη0 _).2 ArithmeticFunction.vonMangoldt_nonneg
      _ = (1 / η) * ∑ n ∈ (Finset.Ioc 0 ⌊y + h⌋₊).filter (fun n => ¬ n.Prime), Λ n := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (8 * y ^ (1 / 16 : ℝ)) * (8 * u₀ * y ^ (1 / 2 : ℝ)) :=
          mul_le_mul h1η_16 hpsi_theta
            (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
      _ = (64 * u₀ * (y ^ (7 / 16 : ℝ))⁻¹) * y := by
          calc (8 * y ^ (1 / 16 : ℝ)) * (8 * u₀ * y ^ (1 / 2 : ℝ))
              = 64 * u₀ * (y ^ (1 / 16 : ℝ) * y ^ (1 / 2 : ℝ)) := by ring
            _ = (64 * u₀ * (y ^ (7 / 16 : ℝ))⁻¹) * y := by rw [hy916]; ring
      _ ≤ (1 / 10 : ℝ) * y := mul_le_mul_of_nonneg_right hu₀_rpow hy_pos.le
  -- Combine `K_y u₀ η 1 ≥ y` with `hE1..hE5` to extract a prime `p ∈ (y, y + y ^ τ₀]`
  set S_all : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊y + h⌋₊, (Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ))
  have hS_sub_K1 : ‖(S_all : ℂ) - K_y u₀ η 1‖ ≤ (4 / 10 : ℝ) * y := by
    set I_T₁ : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ in (-T₁)..T₁,
        (-logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) *
          K_y u₀ η ((σ₁ : ℂ) + (t : ℂ) * I)
    calc ‖(S_all : ℂ) - K_y u₀ η 1‖
        = ‖((S_all : ℂ) - I_T₁) + (I_T₁ - K_y u₀ η 1)‖ := by congr 1; ring
      _ ≤ ‖(S_all : ℂ) - I_T₁‖ + ‖I_T₁ - K_y u₀ η 1‖ := norm_add_le _ _
      _ ≤ (1 / 10 : ℝ) * y + ((1 / 10 : ℝ) * y + (1 / 10 : ℝ) * y + (1 / 10 : ℝ) * y) :=
          add_le_add hE1 (hcontour.trans (by linarith only [hE2, hE3, hE4]))
      _ = (4 / 10 : ℝ) * y := by ring
  have hK1_ge_y : y ≤ (K_y u₀ η 1).re := by
    have h := (re_K_y_one_ge (u₀ := u₀) hη0).1
    rwa [hexp_u₀] at h
  have hS_all_ge : (6 / 10 : ℝ) * y ≤ S_all := by
    have hre_diff : (K_y u₀ η 1).re - S_all ≤ ‖(S_all : ℂ) - K_y u₀ η 1‖ := by
      have h1 : (K_y u₀ η 1 - (S_all : ℂ)).re ≤ ‖K_y u₀ η 1 - (S_all : ℂ)‖ :=
        Complex.re_le_norm _
      rw [norm_sub_rev] at h1
      simpa only [Complex.sub_re, Complex.ofReal_re] using h1
    linarith only [hK1_ge_y, hre_diff, hS_sub_K1]
  have hsplit_prime :
      (∑ p ∈ (Finset.Ioc 0 ⌊y + h⌋₊).filter Nat.Prime,
          (Λ p) * bSpline4 η (u₀ - Real.log (p : ℝ))) +
        (∑ n ∈ (Finset.Ioc 0 ⌊y + h⌋₊).filter (fun n => ¬ n.Prime),
          (Λ n) * bSpline4 η (u₀ - Real.log (n : ℝ))) = S_all :=
    Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊y + h⌋₊) Nat.Prime _
  have hprime_sum_pos :
      0 < ∑ p ∈ (Finset.Ioc 0 ⌊y + h⌋₊).filter Nat.Prime,
        (Λ p) * bSpline4 η (u₀ - Real.log (p : ℝ)) := by
    linarith only [hsplit_prime, hS_all_ge, hE5, hy_pos]
  have hex_prime : ∃ p ∈ (Finset.Ioc 0 ⌊y + h⌋₊).filter Nat.Prime,
      0 < (Λ p) * bSpline4 η (u₀ - Real.log (p : ℝ)) := by
    by_contra! hall_np
    have hnp : (∑ p ∈ (Finset.Ioc 0 ⌊y + h⌋₊).filter Nat.Prime,
        (Λ p) * bSpline4 η (u₀ - Real.log (p : ℝ))) ≤ 0 :=
      Finset.sum_nonpos hall_np
    linarith only [hprime_sum_pos, hnp]
  obtain ⟨p, hp_mem, hp_term_pos⟩ := hex_prime
  obtain ⟨hp_Ioc, hp_prime⟩ := Finset.mem_filter.mp hp_mem
  have hp_le_yh : (p : ℝ) ≤ y + y ^ τ₀ :=
    (Nat.le_floor_iff (by positivity : 0 ≤ y + h)).mp (Finset.mem_Ioc.mp hp_Ioc).2
  have hy_lt_p : y < (p : ℝ) := by
    by_contra! hp_le_y
    have hlog_le : Real.log (p : ℝ) ≤ u₀ :=
      Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) hp_le_y
    have hb0 : bSpline4 η (u₀ - Real.log (p : ℝ)) = 0 :=
      bSpline4_eq_zero_of_nonneg hη0 (by linarith only [hlog_le])
    rw [hb0, mul_zero] at hp_term_pos
    exact lt_irrefl 0 hp_term_pos
  exact ⟨p, hp_prime, hy_lt_p, hp_le_yh⟩

/-!
## 7. Unconditional Discharge of Erdős (1944), Nicolas (1971), `JSP-000315`, and Erdős #381
-/

/-- **Erdős (1944) Pointwise Highly Composite Short-Gap Theorem (Unconditional):**
There exists `c > 0` such that every sufficiently large highly composite number `n` is followed
by a highly composite number `n₁` satisfying `n < n₁ ≤ n * (1 + (Real.log n) ^ (-c))`. -/
theorem erdos_pointwise_next_hcn_gap :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, IsHighlyComposite n →
        ∃ n₁ : ℕ, IsHighlyComposite n₁ ∧ n < n₁ ∧
          (n₁ : ℝ) ≤ (n : ℝ) * (1 + (Real.log n) ^ (-c)) :=
  erdos_pointwise_next_hcn_gap_of_shortInterval hoheisel_short_interval_primes

/-- **Erdős (1944) Main Counting Lower Bound (Unconditional):**
There exists `c > 0` such that `(Real.log x) ^ (1 + c) ≤ (highlyCompositeCount x : ℝ)` for all
sufficiently large `x : ℝ`. -/
theorem erdos_1944_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (1 + c) ≤ (highlyCompositeCount x : ℝ) :=
  erdos_1944_lower_bound_of_shortInterval hoheisel_short_interval_primes

/-- **Nicolas (1971) Main Counting Upper Bound (Unconditional):**
There exists `C > 0` such that `(highlyCompositeCount x : ℝ) ≤ (Real.log x) ^ C` for all
sufficiently large `x : ℝ`. -/
theorem nicolas_1971_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in atTop, (highlyCompositeCount x : ℝ) ≤ (Real.log x) ^ C :=
  nicolas_1971_upper_bound_of_shortInterval hoheisel_short_interval_primes

/-- **JSP-000315 — Unconditional Two-Sided Polynomial-in-`log x` Growth of Highly Composite Numbers
(Erdős 1944 + Nicolas 1971 + Hoheisel 1930):**
There exist constants `0 < c` and `1 + c ≤ C` such that
`(log x) ^ (1 + c) ≤ Q(x) ≤ (log x) ^ C` for all sufficiently large `x : ℝ`. -/
theorem jsp_000315_highly_composite_growth :
    ∃ c C : ℝ, 0 < c ∧ 1 + c ≤ C ∧
      ∀ᶠ x : ℝ in atTop,
        (Real.log x) ^ (1 + c) ≤ (highlyCompositeCount x : ℝ) ∧
          (highlyCompositeCount x : ℝ) ≤ (Real.log x) ^ C :=
  jsp_000315_highly_composite_growth_of_shortInterval hoheisel_short_interval_primes

/-- **Unconditional Negative Resolution of Erdős Problem #381 (Asymptotic `≫_k` Formulation):**
It is *false* that for every integer `k ≥ 1`, `Q(x) ≫_k (log x) ^ k` eventually. -/
theorem erdos_381_neg :
    ¬ ∀ k : ℕ, 1 ≤ k →
      ∃ c_k : ℝ, 0 < c_k ∧
        ∀ᶠ x : ℝ in atTop, c_k * (Real.log x) ^ k ≤ (highlyCompositeCount x : ℝ) :=
  erdos_381_neg_of_shortInterval hoheisel_short_interval_primes

/-- **Unconditional Negative Resolution of Erdős Problem #381 (Monic `(log x) ^ k` Formulation,
Erdős 1944, p. 130):**
It is *false* that for every integer `k ≥ 1`, `(log x) ^ k ≤ Q(x)` eventually. -/
theorem erdos_381_neg_monic :
    ¬ ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ x : ℝ in atTop, (Real.log x) ^ k ≤ (highlyCompositeCount x : ℝ) :=
  erdos_381_neg_monic_of_shortInterval hoheisel_short_interval_primes

end Erdos381
