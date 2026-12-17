module

public import Erdos381.Basic
public import Erdos381.AnalyticTools
public import Erdos381.Log2Log3Measure
public import Erdos381.LowerBound
public import Mathlib.Data.Finset.Pi

/-!
# Nicolas (1971) Benefit Decay, Profile Localization & Upper Bound `Q(x) ≤ (log x)^C`

This module formalizes J.-L. Nicolas's (1971) upper bound theorem
(*Répartition des nombres hautement composés de Ramanujan*, Canad. J. Math. **23**, 116–130)
and combines it with `Erdos381.LowerBound` (`Erdős 1944`) and `Erdos381.Log2Log3Measure`
(`|v * (log(3/2) / log 2) - u| ≥ c₁ / v^6`) to resolve Erdős Problem #381 negatively under
`ShortIntervalPrimeHypothesis`:

1. **Critical Thresholds & Nicolas Propositions 2, 3, and 4:**
   Exact threshold characterization `le_optExp_iff_le_critEps`, `nicolas_prop_2` (benefit
   bracketing), `nicolas_prop_3` (Bertrand `O(1)` benefit bound), downward-closed prime level sets,
   and `nicolas_prop_4` (Chebyshev square-root prime-count bound around transition scales `x_k`).
2. **Zero-Benefit Tie-Toggling Envelope (`IsZeroBenefit`):**
   Elementary finite-set toggling of tied optimal primes at critical parameters `ε₀`, yielding for
   every divisor threshold `D ≥ 2` a zero-benefit maximizer `N*` with `σ 0 N* ≤ D < 2 * σ 0 N*`
   (bypassing the Four/Six Exponentials conjecture completely).
3. **Continued-Fraction-Free Dirichlet Mesh & Nicolas Théorème 1:**
   `cf_free_dirichlet_benefit_mesh` and `zeroBenefit_band_benefit_bound` /
   `nicolas_theorem_1_of_shortInterval`, proving `benefit ε A ≤ C₁ * x ^ (-γ)` across the entire
   factor-of-4 divisor band `[σ 0 N*, 4 * σ 0 N*]`.
4. **Nicolas Propositions 5–6 & Théorème 3 (Divisor-Band Profile Count):**
   Uniform exponent localization `|v_p(A) - optExp ε p| ≤ 1`, hatched-zone `< 1` width above
   constant layer `k'`, the `k'' = ⌊4 * log x⌋₊` cutoff, and polynomial-in-`x` profile counting.
5. **Nicolas Théorème 4, JSP-000315 Growth, and Negative Resolution of Erdős #381:**
   `nicolas_1971_upper_bound_of_shortInterval`, `jsp_000315_highly_composite_growth_of_shortInterval`,
   `erdos_381_neg_of_shortInterval`, and `erdos_381_neg_monic_of_shortInterval`.
-/

@[expose] public section

open Filter Finset Real
open scoped ArithmeticFunction.sigma BigOperators

namespace Erdos381

/-! ### 1. Critical Thresholds, Prime Level Sets, and Nicolas Propositions 2–4 -/

/-- Critical parameter `ε(p, k) = log((k + 1) / k) / log p` at which prime `p`'s optimal exponent
jumps from `k - 1` to `k`. -/
noncomputable def critEps (p k : ℕ) : ℝ :=
  Real.log (((k : ℝ) + 1) / (k : ℝ)) / Real.log (p : ℝ)

/-- Transition scale `x_k(ε) = ((k + 1) / k) ^ (1 / ε)` for exponent layer `k ≥ 1`. -/
noncomputable def layerScale (ε : ℝ) (k : ℕ) : ℝ :=
  (((k : ℝ) + 1) / (k : ℝ)) ^ (1 / ε)

theorem critEps_pos {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) : 0 < critEps p k := by
  unfold critEps
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : (1 : ℝ) < ((k : ℝ) + 1) / (k : ℝ) := by
    rw [one_lt_div hk_pos]
    linarith
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  exact div_pos (Real.log_pos h1) (Real.log_pos hp1)

theorem critEps_le_one {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) : critEps p k ≤ 1 := by
  unfold critEps
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
  rw [div_le_one (Real.log_pos hp1)]
  have hfrac : ((k : ℝ) + 1) / (k : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hk_pos]
    linarith
  calc Real.log (((k : ℝ) + 1) / (k : ℝ))
      ≤ Real.log 2 := Real.log_le_log (by positivity) hfrac
    _ ≤ Real.log (p : ℝ) := Real.log_le_log two_pos hp2

theorem critEps_two_one : critEps 2 1 = 1 := by
  unfold critEps
  norm_num

theorem layerScale_pos {ε : ℝ} {k : ℕ} (hk : 1 ≤ k) : 0 < layerScale ε k := by
  unfold layerScale
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact Real.rpow_pos_of_pos (by positivity) _

theorem layerScale_one (ε : ℝ) : layerScale ε 1 = (2 : ℝ) ^ (1 / ε) := by
  unfold layerScale
  norm_num

theorem layerScale_eq_x_rpow {ε : ℝ} (_hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    layerScale ε k =
      ((2 : ℝ) ^ (1 / ε)) ^ (Real.log (1 + 1 / (k : ℝ)) / Real.log 2) := by
  unfold layerScale
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfrac : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
    field_simp [hk_pos.ne']
  rw [hfrac, ← Real.rpow_mul two_pos.le]
  have hbase : (1 + 1 / (k : ℝ)) = (2 : ℝ) ^ (Real.log (1 + 1 / (k : ℝ)) / Real.log 2) := by
    rw [Real.rpow_def_of_pos two_pos]
    have : Real.log 2 * (Real.log (1 + 1 / (k : ℝ)) / Real.log 2) =
        Real.log (1 + 1 / (k : ℝ)) := mul_div_cancel₀ _ hlog2.ne'
    rw [this, Real.exp_log (by positivity)]
  conv_lhs => rw [hbase]
  rw [← Real.rpow_mul two_pos.le, mul_comm]

theorem mul_log_layerScale {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ε * Real.log (layerScale ε k) = Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
  unfold layerScale
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Real.log_rpow (by positivity)]
  field_simp [hε.ne']

theorem layerScale_rpow_eps {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    (layerScale ε k) ^ ε = ((k : ℝ) + 1) / (k : ℝ) := by
  unfold layerScale
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one]

/-- Exact characterization of `k ≤ optExp ε p` in terms of `(p : ℝ) ^ ε ≤ (k + 1) / k`. -/
theorem le_optExp_iff_rpow_le {ε : ℝ} (hε : 0 < ε) {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    k ≤ optExp ε p ↔ (p : ℝ) ^ ε ≤ ((k : ℝ) + 1) / (k : ℝ) := by
  unfold optExp
  have hd_pos : 0 < (p : ℝ) ^ ε - 1 := rpow_sub_one_pos hε hp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hd_pos]
  constructor
  · intro h
    rw [le_div_iff₀ hk_pos]
    linarith
  · intro h
    have := (le_div_iff₀ hk_pos).mp h
    linarith

/-- Exact characterization of `k ≤ optExp ε p` in terms of `ε ≤ critEps p k`. -/
theorem le_optExp_iff_le_critEps {ε : ℝ} (hε : 0 < ε) {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    k ≤ optExp ε p ↔ ε ≤ critEps p k := by
  rw [le_optExp_iff_rpow_le hε hp hk]
  unfold critEps
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  rw [le_div_iff₀ hlogp, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hp_pos ε) (by positivity),
    Real.log_rpow hp_pos]

/-- Exact characterization of `k ≤ optExp ε p` in terms of `(p : ℝ) ≤ layerScale ε k`. -/
theorem le_optExp_iff_le_layerScale {ε : ℝ} (hε : 0 < ε) {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    k ≤ optExp ε p ↔ (p : ℝ) ≤ layerScale ε k := by
  rw [le_optExp_iff_rpow_le hε hp hk]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  constructor
  · intro h
    calc (p : ℝ) = ((p : ℝ) ^ ε) ^ (1 / ε) := by
          rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hε.ne', Real.rpow_one]
      _ ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (1 / ε) :=
          Real.rpow_le_rpow (by positivity) h (by positivity)
  · intro h
    calc (p : ℝ) ^ ε ≤ (layerScale ε k) ^ ε :=
          Real.rpow_le_rpow hp_pos.le h hε.le
      _ = ((k : ℝ) + 1) / (k : ℝ) := layerScale_rpow_eps hε hk

theorem rpow_eq_of_eq_critEps {ε : ℝ} {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    (heq : ε = critEps p k) :
    (p : ℝ) ^ ε = ((k : ℝ) + 1) / (k : ℝ) := by
  subst heq
  unfold critEps
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  rw [Real.rpow_def_of_pos hp_pos, mul_div_cancel₀ _ hlogp.ne', Real.exp_log (by positivity)]

/-- The smallest prime strictly greater than `n`. -/
def nextPrime (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (n + 1))

theorem nextPrime_prime (n : ℕ) : (nextPrime n).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (n + 1))).2

theorem lt_nextPrime (n : ℕ) : n < nextPrime n :=
  Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (n + 1))).1

theorem nextPrime_le_of_prime {n p : ℕ} (hnp : n < p) (hp : p.Prime) : nextPrime n ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes (n + 1)) ⟨Nat.succ_le_of_lt hnp, hp⟩

theorem nextPrime_le_two_mul {n : ℕ} (hn : 1 ≤ n) : nextPrime n ≤ 2 * n := by
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  exact (nextPrime_le_of_prime hnp hp).trans hp2

/-- **Nicolas (1971), Proposition 2 (Benefit Bracketing):**
If `A` is highly composite and `1 ≤ M, M'` satisfy `σ 0 M ≤ σ 0 A ≤ σ 0 M'`, then
`benefit ε A ≤ benefit ε M' + Real.log ((σ 0 M' : ℝ) / (σ 0 M : ℝ))`. -/
theorem nicolas_prop_2 {ε : ℝ} (hε : 0 < ε) {A M M' : ℕ}
    (hA : IsHighlyComposite A) (hM : 1 ≤ M) (hM' : 1 ≤ M')
    (hd1 : σ 0 M ≤ σ 0 A) (hd2 : σ 0 A ≤ σ 0 M') :
    benefit ε A ≤ benefit ε M' + Real.log ((σ 0 M' : ℝ) / (σ 0 M : ℝ)) := by
  have hAM' : A ≤ M' := hA.le_of_sigma_zero_le hM' hd2
  have hlogA : Real.log (A : ℝ) ≤ Real.log (M' : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hA.pos) (Nat.cast_le.mpr hAM')
  have hσM_pos : (0 : ℝ) < (σ 0 M : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hM)
  have hσM'_pos : (0 : ℝ) < (σ 0 M' : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hM')
  have hlogσ : Real.log (σ 0 M : ℝ) ≤ Real.log (σ 0 A : ℝ) :=
    Real.log_le_log hσM_pos (Nat.cast_le.mpr hd1)
  rw [benefit_eq_log_objective_sub hε hA.1, benefit_eq_log_objective_sub hε hM',
    Real.log_div hσM'_pos.ne' hσM_pos.ne']
  nlinarith

/-- **Nicolas (1971), Proposition 3 (`O(1)` Bertrand Benefit Bound):**
For `0 < ε ≤ 1` and any highly composite `A` with
`superiorHCN ε ≤ A ≤ superiorHCN ε * nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊`,
`benefit ε A ≤ ε + Real.log 2`. -/
theorem nicolas_prop_3 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {A : ℕ}
    (hA : IsHighlyComposite A)
    (hNA : superiorHCN ε ≤ A)
    (hANP : A ≤ superiorHCN ε * nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊) :
    benefit ε A ≤ ε + Real.log 2 := by
  set x : ℝ := (2 : ℝ) ^ (1 / ε)
  set N : ℕ := superiorHCN ε
  set P : ℕ := nextPrime ⌊x⌋₊
  have hx_ge2 : (2 : ℝ) ≤ x := by
    have h1 : (1 : ℝ) ≤ 1 / ε := one_le_div hε |>.mpr hε1
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (1 / ε) := Real.rpow_le_rpow_of_exponent_le one_lt_two.le h1
  have hfl_ge1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr (by linarith)
  have hP_prime : P.Prime := nextPrime_prime ⌊x⌋₊
  have hP_gt : ⌊x⌋₊ < P := lt_nextPrime ⌊x⌋₊
  have hP_le : P ≤ 2 * ⌊x⌋₊ := nextPrime_le_two_mul hfl_ge1
  have hP_real_le : (P : ℝ) ≤ 2 * x := by
    calc (P : ℝ) ≤ ((2 * ⌊x⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hP_le
      _ = 2 * (⌊x⌋₊ : ℝ) := by push_cast; ring
      _ ≤ 2 * x := mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) two_pos.le
  have hN_pos : 0 < N := superiorHCN_pos ε
  have hNP_one : 1 ≤ N * P := Nat.mul_pos hN_pos hP_prime.pos
  have hP_ndvd : ¬ P ∣ N := by
    intro hdvd
    have hmem : P ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hP_prime, hdvd, hN_pos.ne'⟩
    rw [primeFactors_superiorHCN hε, Nat.mem_primesLE] at hmem
    change P ≤ ⌊x⌋₊ ∧ P.Prime at hmem
    omega
  have hσ_NP : σ 0 (N * P) = 2 * σ 0 N :=
    sigma_zero_mul_prime_of_not_dvd hN_pos.ne' hP_prime hP_ndvd
  have hlogx : ε * Real.log x = Real.log 2 := by
    dsimp [x]
    rw [Real.log_rpow two_pos]
    field_simp [hε.ne']
  have hben_NP : benefit ε (N * P) ≤ ε := by
    rw [benefit_eq_log_objective_sub hε hNP_one, hσ_NP]
    have hσN_pos : (0 : ℝ) < (σ 0 N : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hN_pos)
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hP_real_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_prime.pos
    push_cast
    rw [Real.log_mul two_ne_zero hσN_pos.ne', Real.log_mul hN_real_pos.ne' hP_real_pos.ne']
    have hlogP : Real.log (P : ℝ) ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul two_ne_zero (by linarith : x ≠ 0)]
      exact Real.log_le_log hP_real_pos hP_real_le
    have hlog2_le1 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    nlinarith
  have hσN_le_A : σ 0 N ≤ σ 0 A := by
    rcases eq_or_lt_of_le hNA with rfl | hlt
    · exact le_rfl
    · exact (hA.2 N hN_pos hlt).le
  rcases le_or_gt (σ 0 A) (σ 0 (N * P)) with hσ_le | hσ_gt
  · have hprop2 := nicolas_prop_2 hε hA hN_pos hNP_one hσN_le_A hσ_le
    have hσN_pos : (0 : ℝ) < (σ 0 N : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hN_pos)
    have hquot : ((σ 0 (N * P) : ℝ) / (σ 0 N : ℝ)) = 2 := by
      rw [hσ_NP]
      push_cast
      exact mul_div_cancel_right₀ 2 hσN_pos.ne'
    rw [hquot] at hprop2
    linarith
  · rw [benefit_eq_log_objective_sub hε hA.1]
    have hben_NP_eq := benefit_eq_log_objective_sub hε hNP_one
    have hlogA : Real.log (A : ℝ) ≤ Real.log ((N * P : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hA.pos) (Nat.cast_le.mpr hANP)
    have hlogσ : Real.log (σ 0 (N * P) : ℝ) < Real.log (σ 0 A : ℝ) :=
      Real.log_lt_log (Nat.cast_pos.mpr (sigma_zero_pos hNP_one)) (Nat.cast_lt.mpr hσ_gt)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith

/-- The finite set of primes `p` dividing `A` with `k ≤ A.factorization p`. -/
def expLevelSet (A k : ℕ) : Finset ℕ :=
  A.primeFactors.filter (fun p => k ≤ A.factorization p)

/-- The number of primes `p` dividing `A` with `k ≤ A.factorization p`. -/
def expLevelCard (A k : ℕ) : ℕ :=
  (expLevelSet A k).card

theorem mem_expLevelSet_iff {A k p : ℕ} (hA : A ≠ 0) (hk : 1 ≤ k) :
    p ∈ expLevelSet A k ↔ p.Prime ∧ k ≤ A.factorization p := by
  simp only [expLevelSet, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, _, _⟩, hkp⟩
    exact ⟨hp, hkp⟩
  · rintro ⟨hp, hkp⟩
    refine ⟨⟨hp, ?_, hA⟩, hkp⟩
    exact (hp.dvd_iff_one_le_factorization hA).mpr (hk.trans hkp)

/-- A finite set of primes `U` is *downward-closed among primes* if every prime `p ≤ q ∈ U`
also belongs to `U`. -/
def IsPrimePrefix (U : Finset ℕ) : Prop :=
  (∀ p ∈ U, p.Prime) ∧ ∀ ⦃q p : ℕ⦄, q ∈ U → p.Prime → p ≤ q → p ∈ U

theorem isPrimePrefix_primesLE (B : ℕ) : IsPrimePrefix (Nat.primesLE B) := by
  refine ⟨fun p hp => Nat.prime_of_mem_primesLE hp, fun q p hq hp hpq => ?_⟩
  rw [Nat.mem_primesLE] at hq ⊢
  exact ⟨hpq.trans hq.1, hp⟩

theorem isPrimePrefix_expLevelSet {A : ℕ} (hA : IsHighlyComposite A) {k : ℕ} (hk : 1 ≤ k) :
    IsPrimePrefix (expLevelSet A k) := by
  refine ⟨fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1,
    fun q p hq hp hpq => ?_⟩
  rw [mem_expLevelSet_iff hA.ne_zero hk] at hq ⊢
  exact ⟨hp, hq.2.trans (factorization_anti_le_of_isHighlyComposite hA hp hq.1 hpq)⟩

/-- Any two prime-prefix sets are comparable under inclusion (`U ⊆ V ∨ V ⊆ U`). -/
theorem isPrimePrefix_total {U V : Finset ℕ} (hU : IsPrimePrefix U) (hV : IsPrimePrefix V) :
    U ⊆ V ∨ V ⊆ U := by
  by_cases hUV : U ⊆ V
  · exact Or.inl hUV
  · right
    rw [Finset.not_subset] at hUV
    obtain ⟨q, hqU, hqV⟩ := hUV
    intro p hpV
    have hp_prime : p.Prime := hV.1 p hpV
    have hq_prime : q.Prime := hU.1 q hqU
    have hpq : p ≤ q := by
      by_contra! hqp
      exact hqV (hV.2 hpV hq_prime hqp.le)
    exact hU.2 hqU hp_prime hpq

theorem isPrimePrefix_subset_of_card_le {U V : Finset ℕ}
    (hU : IsPrimePrefix U) (hV : IsPrimePrefix V) (hcard : U.card ≤ V.card) :
    U ⊆ V := by
  rcases isPrimePrefix_total hU hV with hsub | hsup
  · exact hsub
  · exact (Finset.eq_of_subset_of_card_le hsup hcard).symm.subset

theorem isPrimePrefix_eq_of_card_eq {U V : Finset ℕ}
    (hU : IsPrimePrefix U) (hV : IsPrimePrefix V) (hcard : U.card = V.card) :
    U = V :=
  Finset.eq_of_subset_of_card_le (isPrimePrefix_subset_of_card_le hU hV hcard.le) hcard.ge

theorem optExp_levelSet_eq_primesLE {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    (superiorHCN ε).primeFactors.filter (fun p => k ≤ optExp ε p) =
      Nat.primesLE ⌊layerScale ε k⌋₊ := by
  ext p
  rw [primeFactors_superiorHCN hε, Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, hp⟩, hkp⟩
    have hle : (p : ℝ) ≤ layerScale ε k := (le_optExp_iff_le_layerScale hε hp.two_le hk).mp hkp
    exact ⟨(Nat.le_floor_iff (layerScale_pos hk).le).mpr hle, hp⟩
  · rintro ⟨hp_fl, hp⟩
    have hle : (p : ℝ) ≤ layerScale ε k := (Nat.le_floor_iff (layerScale_pos hk).le).mp hp_fl
    have hkp : k ≤ optExp ε p := (le_optExp_iff_le_layerScale hε hp.two_le hk).mpr hle
    exact ⟨⟨le_cutoff_of_optExp_pos hε (lt_of_lt_of_le hk hkp), hp⟩, hkp⟩

private theorem sum_range_cast_ge_sq_div_four {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (2 : ℕ) / 4 ≤ ∑ i ∈ Finset.range n, (i : ℝ) := by
  have hsum_nat : (∑ i ∈ Finset.range n, i) * 2 = n * (n - 1) :=
    Finset.sum_range_id_mul_two n
  have hcast : (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : (((∑ i ∈ Finset.range n, i) * 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hsum_nat
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h1
    exact h1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- **Nicolas (1971), Proposition 4 (Chebyshev Square-Root Localization Around `x_k`):**
For every fixed exponent level `k ≥ 2`, there exists `C₄ > 0` such that for all sufficiently
small `ε > 0` and every highly composite `A` with
`superiorHCN ε ≤ A ≤ superiorHCN ε * nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊`,
`|(expLevelCard A k : ℝ) - (Nat.primeCounting ⌊layerScale ε k⌋₊ : ℝ)| ≤ C₄ * √(layerScale ε k * log (2 ^ (1 / ε)))`. -/
theorem nicolas_prop_4 {k : ℕ} (hk : 2 ≤ k) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ A : ℕ, IsHighlyComposite A →
          superiorHCN ε ≤ A →
          A ≤ superiorHCN ε * nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊ →
          |(expLevelCard A k : ℝ) - (Nat.primeCounting ⌊layerScale ε k⌋₊ : ℝ)| ≤
            C₄ * Real.sqrt (layerScale ε k * Real.log ((2 : ℝ) ^ (1 / ε))) := by
  have hk1 : 1 ≤ k := by omega
  let θ_k : ℝ := Real.log (1 + 1 / (k : ℝ)) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ_k_pos : 0 < θ_k := by
    dsimp [θ_k]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    exact div_pos (Real.log_pos (by linarith [one_div_pos.mpr hk_pos])) hlog2
  -- Choose `x` large enough that `x_k ≥ 600000` and `10 * √(x_k * log x) + 1 ≤ (1 / 2) * x_k / log x`
  let X_min : ℝ :=
    max ((600000 : ℝ) ^ (1 / θ_k))
      (max 16 (((44 : ℝ) * (6 / θ_k) ^ ((3 : ℝ) / 2)) ^ (4 / θ_k)))
  have hX_min_gt1 : 1 < X_min := by
    have : (16 : ℝ) ≤ X_min := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  let ε_max : ℝ := min (1 / 2) (Real.log 2 / Real.log X_min)
  have hε_max_pos : 0 < ε_max := by
    dsimp [ε_max]
    exact lt_min (by norm_num) (div_pos hlog2 (Real.log_pos hX_min_gt1))
  refine ⟨11, by norm_num, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds hε_max_pos] with ε hε_lt hε_mem A hA hNA hANP
  have hε : 0 < ε := hε_mem
  have hε_le1 : ε ≤ 1 := (hε_lt.trans_le (min_le_left _ _)).le.trans (by norm_num)
  have hben_le2 : benefit ε A ≤ 2 := by
    have h3 := nicolas_prop_3 hε hε_le1 hA hNA hANP
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    linarith
  set x : ℝ := (2 : ℝ) ^ (1 / ε)
  set x_k : ℝ := layerScale ε k
  have hx_eq : x_k = x ^ θ_k := layerScale_eq_x_rpow hε hk1
  have hε_le_X : ε ≤ Real.log 2 / Real.log X_min := hε_lt.le.trans (min_le_right _ _)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos two_pos (1 / ε)
  have hX_le_x : X_min ≤ x := by
    have hlogX_pos : 0 < Real.log X_min := Real.log_pos hX_min_gt1
    have h1 : Real.log X_min ≤ (1 / ε) * Real.log 2 := by
      have := (le_div_iff₀ hlogX_pos).mp hε_le_X
      rw [one_div_mul_eq_div, le_div_iff₀ hε]
      linarith
    have hlogx : Real.log x = (1 / ε) * Real.log 2 := Real.log_rpow two_pos _
    rw [← Real.exp_log (lt_trans zero_lt_one hX_min_gt1), ← Real.exp_log hx_pos]
    exact Real.exp_le_exp.mpr (h1.trans_eq hlogx.symm)
  have hx16 : 16 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hX_le_x
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have h2_le : Real.exp 1 ≤ x := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx16
    have := Real.log_le_log (Real.exp_pos 1) h2_le
    rwa [Real.log_exp] at this
  have hxk_600k : 600000 ≤ x_k := by
    have h1 : (600000 : ℝ) ^ (1 / θ_k) ≤ x := (le_max_left _ _).trans hX_le_x
    calc (600000 : ℝ)
        = ((600000 : ℝ) ^ (1 / θ_k)) ^ θ_k := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hθ_k_pos.ne', Real.rpow_one]
      _ ≤ x ^ θ_k := Real.rpow_le_rpow (by positivity) h1 hθ_k_pos.le
      _ = x_k := hx_eq.symm
  have hsqrt_ge1 : 1 ≤ Real.sqrt (x_k * Real.log x) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  -- Show `10 * √(x_k * log x) + 1 ≤ (1 / 2) * x_k / log x`
  have hcheb_room :
      10 * Real.sqrt (x_k * Real.log x) + 1 ≤ (1 / 2 : ℝ) * x_k / Real.log x := by
    have hlogx_rpow : Real.log x ≤ (6 / θ_k) * x ^ (θ_k / 6) := by
      have h := Real.log_le_rpow_div hx_pos.le (ε := θ_k / 6) (by positivity)
      have : x ^ (θ_k / 6) / (θ_k / 6) = (6 / θ_k) * x ^ (θ_k / 6) := by
        field_simp [hθ_k_pos.ne']
      rwa [this] at h
    have h11 : 10 * Real.sqrt (x_k * Real.log x) + 1 ≤ 11 * Real.sqrt (x_k * Real.log x) := by
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hsq_lhs :
        (11 * Real.sqrt (x_k * Real.log x)) * Real.log x =
          11 * (x_k ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((3 : ℝ) / 2)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      have hpow : (Real.log x) ^ ((1 : ℝ) / 2) * Real.log x = (Real.log x) ^ ((3 : ℝ) / 2) := by
        calc (Real.log x) ^ ((1 : ℝ) / 2) * Real.log x
            = (Real.log x) ^ ((1 : ℝ) / 2) * (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log x) ^ ((3 : ℝ) / 2) := by
              rw [← Real.rpow_add (by positivity)]
              norm_num
      calc 11 * (x_k ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((1 : ℝ) / 2)) * Real.log x
          = 11 * (x_k ^ ((1 : ℝ) / 2) * ((Real.log x) ^ ((1 : ℝ) / 2) * Real.log x)) := by ring
        _ = 11 * (x_k ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((3 : ℝ) / 2)) := by rw [hpow]
    have hlog32 :
        (Real.log x) ^ ((3 : ℝ) / 2) ≤ ((6 / θ_k) ^ ((3 : ℝ) / 2)) * x ^ (θ_k / 4) := by
      calc (Real.log x) ^ ((3 : ℝ) / 2)
          ≤ ((6 / θ_k) * x ^ (θ_k / 6)) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hlogx_rpow (by norm_num)
        _ = ((6 / θ_k) ^ ((3 : ℝ) / 2)) * (x ^ (θ_k / 6)) ^ ((3 : ℝ) / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = ((6 / θ_k) ^ ((3 : ℝ) / 2)) * x ^ (θ_k / 4) := by
            rw [← Real.rpow_mul hx_pos.le]
            congr 2
            ring
    have hx_quarter : 44 * (6 / θ_k) ^ ((3 : ℝ) / 2) ≤ x ^ (θ_k / 4) := by
      have hbig : (((44 : ℝ) * (6 / θ_k) ^ ((3 : ℝ) / 2)) ^ (4 / θ_k)) ≤ x :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hX_le_x
      calc 44 * (6 / θ_k) ^ ((3 : ℝ) / 2)
          = (((44 : ℝ) * (6 / θ_k) ^ ((3 : ℝ) / 2)) ^ (4 / θ_k)) ^ (θ_k / 4) := by
            rw [← Real.rpow_mul (by positivity)]
            have : (4 / θ_k) * (θ_k / 4) = 1 := by field_simp [hθ_k_pos.ne']
            rw [this, Real.rpow_one]
        _ ≤ x ^ (θ_k / 4) := Real.rpow_le_rpow (by positivity) hbig (by positivity)
    have hprod_xk : x_k ^ ((1 : ℝ) / 2) * x ^ (θ_k / 4) * x ^ (θ_k / 4) = x_k := by
      rw [hx_eq, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      congr 1
      ring
    have hstep1 :
        11 * (x_k ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((3 : ℝ) / 2)) ≤
          11 * (x_k ^ ((1 : ℝ) / 2) * (((6 / θ_k) ^ ((3 : ℝ) / 2)) * x ^ (θ_k / 4))) := by
      gcongr
    have hstep2 :
        11 * (x_k ^ ((1 : ℝ) / 2) * (((6 / θ_k) ^ ((3 : ℝ) / 2)) * x ^ (θ_k / 4))) =
          (1 / 4 : ℝ) * (44 * (6 / θ_k) ^ ((3 : ℝ) / 2)) *
            (x_k ^ ((1 : ℝ) / 2) * x ^ (θ_k / 4)) := by ring
    have hstep3 :
        (1 / 4 : ℝ) * (44 * (6 / θ_k) ^ ((3 : ℝ) / 2)) *
            (x_k ^ ((1 : ℝ) / 2) * x ^ (θ_k / 4)) ≤
          (1 / 4 : ℝ) * x ^ (θ_k / 4) * (x_k ^ ((1 : ℝ) / 2) * x ^ (θ_k / 4)) := by
      gcongr
    have hstep4 :
        (1 / 4 : ℝ) * x ^ (θ_k / 4) * (x_k ^ ((1 : ℝ) / 2) * x ^ (θ_k / 4)) =
          (1 / 4 : ℝ) * x_k := by
      calc (1 / 4 : ℝ) * x ^ (θ_k / 4) * (x_k ^ ((1 : ℝ) / 2) * x ^ (θ_k / 4))
          = (1 / 4 : ℝ) * (x_k ^ ((1 : ℝ) / 2) * x ^ (θ_k / 4) * x ^ (θ_k / 4)) := by ring
        _ = (1 / 4 : ℝ) * x_k := by rw [hprod_xk]
    nlinarith
  -- Set `n₀ = ⌊10 * √(x_k * log x)⌋₊ + 1` and show `|c_k(A) - π(⌊x_k⌋₊)| < n₀ ≤ 11 * √(x_k * log x)`
  let n₀ : ℕ := ⌊10 * Real.sqrt (x_k * Real.log x)⌋₊ + 1
  have hn₀_ge2 : 2 ≤ n₀ := by
    have : 1 ≤ ⌊10 * Real.sqrt (x_k * Real.log x)⌋₊ :=
      (Nat.one_le_floor_iff _).mpr (by linarith)
    omega
  have hn₀_gt : 10 * Real.sqrt (x_k * Real.log x) < (n₀ : ℝ) := by
    simpa [n₀] using Nat.lt_floor_add_one (10 * Real.sqrt (x_k * Real.log x))
  have hn₀_le11 : (n₀ : ℝ) ≤ 11 * Real.sqrt (x_k * Real.log x) := by
    have hfl : (⌊10 * Real.sqrt (x_k * Real.log x)⌋₊ : ℝ) ≤ 10 * Real.sqrt (x_k * Real.log x) :=
      Nat.floor_le (by positivity)
    have : (n₀ : ℝ) = (⌊10 * Real.sqrt (x_k * Real.log x)⌋₊ : ℝ) + 1 := by
      dsimp [n₀]; push_cast; rfl
    linarith
  set U := expLevelSet A k
  set V := Nat.primesLE ⌊x_k⌋₊
  have hU_pref : IsPrimePrefix U := isPrimePrefix_expLevelSet hA hk1
  have hV_pref : IsPrimePrefix V := isPrimePrefix_primesLE ⌊x_k⌋₊
  have hV_card : V.card = Nat.primeCounting ⌊x_k⌋₊ := Nat.primesLE_card_eq_primeCounting ⌊x_k⌋₊
  rw [← hV_card]
  change |(U.card : ℝ) - (V.card : ℝ)| ≤ 11 * Real.sqrt (x_k * Real.log x)
  have hε_eq : ε = Real.log 2 / Real.log x := by
    have hlogx : Real.log x = (1 / ε) * Real.log 2 := Real.log_rpow two_pos _
    rw [hlogx]
    field_simp [hε.ne', hlog2.ne']
  rcases le_or_gt V.card U.card with hVU | hUV
  · -- Case 1: `V ⊆ U` (upward excess above `x_k`)
    have hsub : V ⊆ U := isPrimePrefix_subset_of_card_le hV_pref hU_pref hVU
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hVU))]
    suffices hlt : U.card - V.card < n₀ by
      have hcast : (U.card : ℝ) - (V.card : ℝ) ≤ (n₀ : ℝ) := by
        have : U.card - V.card ≤ n₀ := hlt.le
        have h1 : ((U.card - V.card : ℕ) : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr this
        rwa [Nat.cast_sub hVU] at h1
      exact hcast.trans hn₀_le11
    by_contra! hge
    set T := U \ V
    have hT_card : T.card = U.card - V.card := Finset.card_sdiff_of_subset hsub
    set P5 := primesInIoc x_k (5 * x_k)
    have hP5_card : (n₀ : ℝ) ≤ (P5.card : ℝ) := by
      have hfl : (n₀ : ℝ) ≤ 10 * Real.sqrt (x_k * Real.log x) + 1 := by
        have : (⌊10 * Real.sqrt (x_k * Real.log x)⌋₊ : ℝ) ≤ 10 * Real.sqrt (x_k * Real.log x) :=
          Nat.floor_le (by positivity)
        have heq : (n₀ : ℝ) = (⌊10 * Real.sqrt (x_k * Real.log x)⌋₊ : ℝ) + 1 := by
          dsimp [n₀]; push_cast; rfl
        linarith
      have hxk_le_x : x_k ≤ x := by
        rw [hx_eq]
        calc x ^ θ_k ≤ x ^ (1 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              dsimp [θ_k]
              rw [div_le_one hlog2]
              refine Real.log_le_log (by positivity) ?_
              have : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk1) (by positivity)
              linarith
          _ = x := Real.rpow_one x
      have hlog_xk_le : Real.log x_k ≤ Real.log x := Real.log_le_log (by linarith) hxk_le_x
      have hlog_xk_pos : 0 < Real.log x_k := Real.log_pos (by linarith)
      have h5 := card_primes_Ioc_five_mul_ge hxk_600k
      have hdiv : (1 / 2 : ℝ) * x_k / Real.log x ≤ (1 / 2 : ℝ) * x_k / Real.log x_k :=
        div_le_div_of_nonneg_left (by linarith) hlog_xk_pos hlog_xk_le
      exact (hfl.trans hcheb_room).trans (hdiv.trans h5)
    have hP5_nat : n₀ ≤ P5.card := Nat.cast_le.mp hP5_card
    -- Show `n₀ ≤ (T ∩ P5).card` using downward-closedness of `U`
    have hTP5_ge : n₀ ≤ (T ∩ P5).card := by
      by_cases hP5_sub : P5 ⊆ T
      · exact hP5_nat.trans (Finset.card_le_card (Finset.subset_inter (fun _ h => hP5_sub h) Subset.rfl))
      · rw [Finset.not_subset] at hP5_sub
        obtain ⟨q, hqP5, hqT⟩ := hP5_sub
        obtain ⟨hq_prime, hq_gt, hq_le5⟩ := (mem_primesInIoc (by linarith) (by linarith)).mp hqP5
        have hq_notV : q ∉ V := by
          rw [Nat.mem_primesLE]
          rintro ⟨hq_fl, _⟩
          linarith [(Nat.le_floor_iff (by linarith : 0 ≤ x_k)).mp hq_fl]
        have hq_notU : q ∉ U := fun hqU => hqT (Finset.mem_sdiff.mpr ⟨hqU, hq_notV⟩)
        have hT_sub_P5 : T ⊆ P5 := by
          intro p hpT
          obtain ⟨hpU, hp_notV⟩ := Finset.mem_sdiff.mp hpT
          have hp_prime : p.Prime := hU_pref.1 p hpU
          have hp_gt : x_k < (p : ℝ) := by
            by_contra! hp_le
            exact hp_notV (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by linarith)).mpr hp_le, hp_prime⟩)
          have hp_lt_q : p < q := by
            by_contra! hqp
            exact hq_notU (hU_pref.2 hpU hq_prime hqp)
          have hp_le5 : (p : ℝ) ≤ 5 * x_k := (Nat.cast_le.mpr hp_lt_q.le).trans hq_le5
          exact (mem_primesInIoc (by linarith) (by linarith)).mpr ⟨hp_prime, hp_gt, hp_le5⟩
        rw [Finset.inter_eq_left.mpr hT_sub_P5, hT_card]
        exact hge
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq hTP5_ge
    have hT₀_primes : ∀ p ∈ T₀, p.Prime := fun p hp =>
      hU_pref.1 p (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hT₀_sub hp)).1).1
    -- Lower-bound per-prime benefit on `T₀`
    have hpt_def :
        ∀ p ∈ T₀,
          (ε / (5 * x_k)) * ((p : ℝ) - x_k) ≤
            localGain ε p (optExp ε p) - localGain ε p (A.factorization p) := by
      intro p hp
      obtain ⟨hpT, hpP5⟩ := Finset.mem_inter.mp (hT₀_sub hp)
      obtain ⟨hpU, _⟩ := Finset.mem_sdiff.mp hpT
      obtain ⟨hp_prime, hp_gt, hp_le5⟩ := (mem_primesInIoc (by linarith) (by linarith)).mp hpP5
      have hk_le_fac : k ≤ A.factorization p := (mem_expLevelSet_iff hA.ne_zero hk1).mp hpU |>.2
      have hopt_lt_k : optExp ε p < k := by
        by_contra! hge_opt
        have := (le_optExp_iff_le_layerScale hε hp_prime.two_le hk1).mp hge_opt
        linarith
      have hopt_le_km1 : optExp ε p ≤ k - 1 := by omega
      have hle1 : localGain ε p (k - 1) ≤ localGain ε p (optExp ε p) :=
        localGain_le_optExp hε hp_prime.two_le (k - 1)
      have hle2 : localGain ε p (A.factorization p) ≤ localGain ε p k := by
        rcases eq_or_lt_of_le hk_le_fac with heq | hlt
        · rw [heq]
        · exact (localGain_lt_of_optExp_le hε hp_prime.two_le (by omega) hlt).le
      have hstep :
          localGain ε p (k - 1) - localGain ε p k =
            ε * (Real.log (p : ℝ) - Real.log x_k) := by
        have hs := localGain_succ_sub ε p (k - 1)
        rw [show (k - 1) + 1 = k by omega] at hs
        have hcast1 : ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 := by
          rw [Nat.cast_sub hk1]; push_cast; ring
        have hcast2 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub hk1]; push_cast; ring
        rw [hcast1, hcast2, ← mul_log_layerScale hε hk1] at hs
        dsimp [x_k]
        linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hlog_lb : ((p : ℝ) - x_k) / (5 * x_k) ≤ Real.log (p : ℝ) - Real.log x_k := by
        have h1 : Real.log (x_k / (p : ℝ)) ≤ x_k / (p : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith) hp_pos)
        rw [Real.log_div (by linarith) hp_pos.ne'] at h1
        have h2 : ((p : ℝ) - x_k) / (p : ℝ) ≤ Real.log (p : ℝ) - Real.log x_k := by
          have : 1 - x_k / (p : ℝ) = ((p : ℝ) - x_k) / (p : ℝ) := by
            field_simp [hp_pos.ne']
          linarith
        have h3 : ((p : ℝ) - x_k) / (5 * x_k) ≤ ((p : ℝ) - x_k) / (p : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) hp_pos hp_le5
        exact h3.trans h2
      have hmul :
          (ε / (5 * x_k)) * ((p : ℝ) - x_k) ≤ ε * (Real.log (p : ℝ) - Real.log x_k) := by
        calc (ε / (5 * x_k)) * ((p : ℝ) - x_k)
            = ε * (((p : ℝ) - x_k) / (5 * x_k)) := by ring
          _ ≤ ε * (Real.log (p : ℝ) - Real.log x_k) :=
              mul_le_mul_of_nonneg_left hlog_lb hε.le
      linarith
    -- Order `T₀` via `orderEmbOfFin` so `p_i ≥ ⌊x_k⌋₊ + 1 + i > x_k + i`
    let emb := T₀.orderEmbOfFin hT₀_card
    have hsum_spacing :
        (n₀ : ℝ) ^ (2 : ℕ) / 4 ≤ ∑ p ∈ T₀, ((p : ℝ) - x_k) := by
      let g : ℕ → ℝ := fun j => if h : j < n₀ then (((emb ⟨j, h⟩ : ℕ) : ℝ) - x_k) else 0
      have hrew : ∑ p ∈ T₀, ((p : ℝ) - x_k) = ∑ j ∈ Finset.range n₀, g j := by
        calc ∑ p ∈ T₀, ((p : ℝ) - x_k)
            = ∑ p ∈ Finset.univ.map emb.toEmbedding, ((p : ℝ) - x_k) := by
                rw [Finset.map_orderEmbOfFin_univ T₀ hT₀_card]
          _ = ∑ i : Fin n₀, (((emb i : ℕ) : ℝ) - x_k) := Finset.sum_map _ _ _
          _ = ∑ i : Fin n₀, g i.1 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [g, i.isLt]
          _ = ∑ j ∈ Finset.range n₀, g j := Fin.sum_univ_eq_sum_range g n₀
      rw [hrew]
      refine (sum_range_cast_ge_sq_div_four hn₀_ge2).trans (Finset.sum_le_sum fun j hj => ?_)
      have hj_lt : j < n₀ := Finset.mem_range.mp hj
      simp only [g, hj_lt, ↓reduceDIte]
      have hind : ∀ m : ℕ, (hm : m < n₀) → ⌊x_k⌋₊ + 1 + m ≤ emb ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero =>
          intro hm0
          have hmem0 : emb ⟨0, hm0⟩ ∈ T₀ := Finset.orderEmbOfFin_mem T₀ hT₀_card ⟨0, hm0⟩
          have hpP5 := (Finset.mem_inter.mp (hT₀_sub hmem0)).2
          have hgt := (mem_primesInIoc (by linarith) (by linarith)).mp hpP5 |>.2.1
          have hnot : ¬ (emb ⟨0, hm0⟩ ≤ ⌊x_k⌋₊) := by
            rw [Nat.le_floor_iff (by linarith)]
            linarith
          omega
        | succ m ih =>
          intro hms
          have hm : m < n₀ := Nat.lt_of_succ_lt hms
          have hprev := ih hm
          have hstrict : emb ⟨m, hm⟩ < emb ⟨m + 1, hms⟩ :=
            emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
          omega
      have hnat_ge := hind j hj_lt
      have hfl_gt : x_k < (⌊x_k⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x_k
      have hcast_ge : (⌊x_k⌋₊ : ℝ) + 1 + (j : ℝ) ≤ ((emb ⟨j, hj_lt⟩ : ℕ) : ℝ) := by
        exact_mod_cast hnat_ge
      linarith
    have hben_lb :
        (ε / (5 * x_k)) * ((n₀ : ℝ) ^ (2 : ℕ) / 4) ≤ benefit ε A := by
      calc (ε / (5 * x_k)) * ((n₀ : ℝ) ^ (2 : ℕ) / 4)
          ≤ (ε / (5 * x_k)) * ∑ p ∈ T₀, ((p : ℝ) - x_k) :=
            mul_le_mul_of_nonneg_left hsum_spacing (by positivity)
        _ = ∑ p ∈ T₀, (ε / (5 * x_k)) * ((p : ℝ) - x_k) := Finset.mul_sum _ _ _
        _ ≤ ∑ p ∈ T₀, (localGain ε p (optExp ε p) - localGain ε p (A.factorization p)) :=
            Finset.sum_le_sum hpt_def
        _ ≤ benefit ε A := sum_prime_deficits_le_benefit hε A hT₀_primes
    have hn₀_sq : 100 * (x_k * Real.log x) < (n₀ : ℝ) ^ (2 : ℕ) := by
      have h1 : (10 * Real.sqrt (x_k * Real.log x)) ^ (2 : ℕ) < (n₀ : ℝ) ^ (2 : ℕ) :=
        pow_lt_pow_left₀ hn₀_gt (by positivity) (by decide)
      rwa [mul_pow, Real.sq_sqrt (by positivity), show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num] at h1
    have h5log2 : 5 * Real.log 2 < (ε / (5 * x_k)) * ((n₀ : ℝ) ^ (2 : ℕ) / 4) := by
      rw [hε_eq]
      have hxk_ne : x_k ≠ 0 := by linarith
      have hlogx_ne : Real.log x ≠ 0 := by linarith
      have h1 :
          (Real.log 2 / Real.log x / (5 * x_k)) * ((100 * (x_k * Real.log x)) / 4) =
            5 * Real.log 2 := by
        field_simp [hxk_ne, hlogx_ne]
        ring
      have h2 :
          (Real.log 2 / Real.log x / (5 * x_k)) * ((100 * (x_k * Real.log x)) / 4) <
            (Real.log 2 / Real.log x / (5 * x_k)) * ((n₀ : ℝ) ^ (2 : ℕ) / 4) := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        linarith
      linarith
    have hlog2_gt : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    linarith
  · -- Case 2: `U ⊆ V` (downward deficit below `x_k`)
    have hsub : U ⊆ V := isPrimePrefix_subset_of_card_le hU_pref hV_pref hUV.le
    have hneg : (U.card : ℝ) - (V.card : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hUV.le)
    rw [abs_of_nonpos hneg, neg_sub]
    suffices hlt : V.card - U.card < n₀ by
      have hcast : (V.card : ℝ) - (U.card : ℝ) ≤ (n₀ : ℝ) := by
        have h1 : ((V.card - U.card : ℕ) : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr hlt.le
        rwa [Nat.cast_sub hUV.le] at h1
      exact hcast.trans hn₀_le11
    by_contra! hge
    set T := V \ U
    have hT_card : T.card = V.card - U.card := Finset.card_sdiff_of_subset hsub
    have hT_ge : n₀ ≤ T.card := by omega
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq hT_ge
    have hT₀_primes : ∀ p ∈ T₀, p.Prime := fun p hp =>
      hV_pref.1 p (Finset.mem_sdiff.mp (hT₀_sub hp)).1
    have hpt_def :
        ∀ p ∈ T₀,
          (ε / x_k) * (x_k - (p : ℝ)) ≤
            localGain ε p (optExp ε p) - localGain ε p (A.factorization p) := by
      intro p hp
      obtain ⟨hpV, hp_notU⟩ := Finset.mem_sdiff.mp (hT₀_sub hp)
      obtain ⟨hp_fl, hp_prime⟩ := Nat.mem_primesLE.mp hpV
      have hp_le_xk : (p : ℝ) ≤ x_k := (Nat.le_floor_iff (by linarith)).mp hp_fl
      have hk_le_opt : k ≤ optExp ε p :=
        (le_optExp_iff_le_layerScale hε hp_prime.two_le hk1).mpr hp_le_xk
      have hfac_lt_k : A.factorization p < k := by
        by_contra! hge_fac
        exact hp_notU ((mem_expLevelSet_iff hA.ne_zero hk1).mpr ⟨hp_prime, hge_fac⟩)
      have hle1 : localGain ε p k ≤ localGain ε p (optExp ε p) :=
        localGain_le_of_le_optExp hε hp_prime.two_le hk_le_opt le_rfl
      have hle2 : localGain ε p (A.factorization p) ≤ localGain ε p (k - 1) :=
        localGain_le_of_le_optExp hε hp_prime.two_le (by omega) (by omega)
      have hstep :
          localGain ε p k - localGain ε p (k - 1) =
            ε * (Real.log x_k - Real.log (p : ℝ)) := by
        have hs := localGain_succ_sub ε p (k - 1)
        rw [show (k - 1) + 1 = k by omega] at hs
        have hcast1 : ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 := by
          rw [Nat.cast_sub hk1]; push_cast; ring
        have hcast2 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub hk1]; push_cast; ring
        rw [hcast1, hcast2, ← mul_log_layerScale hε hk1] at hs
        dsimp [x_k]
        linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hlog_lb : (x_k - (p : ℝ)) / x_k ≤ Real.log x_k - Real.log (p : ℝ) := by
        have h1 : Real.log ((p : ℝ) / x_k) ≤ (p : ℝ) / x_k - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hp_pos (by linarith))
        rw [Real.log_div hp_pos.ne' (by linarith)] at h1
        have : 1 - (p : ℝ) / x_k = (x_k - (p : ℝ)) / x_k := by
          field_simp [(by linarith : x_k ≠ 0)]
        linarith
      have hmul :
          (ε / x_k) * (x_k - (p : ℝ)) ≤ ε * (Real.log x_k - Real.log (p : ℝ)) := by
        calc (ε / x_k) * (x_k - (p : ℝ))
            = ε * ((x_k - (p : ℝ)) / x_k) := by ring
          _ ≤ ε * (Real.log x_k - Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_lb hε.le
      linarith
    -- Order `T₀` via `orderEmbOfFin`: `emb j + (n₀ - 1 - j) ≤ emb (n₀ - 1) ≤ ⌊x_k⌋₊ ≤ x_k`
    let emb := T₀.orderEmbOfFin hT₀_card
    have hsum_spacing :
        (n₀ : ℝ) ^ (2 : ℕ) / 4 ≤ ∑ p ∈ T₀, (x_k - (p : ℝ)) := by
      let g : ℕ → ℝ := fun j => if h : j < n₀ then (x_k - ((emb ⟨j, h⟩ : ℕ) : ℝ)) else 0
      have hrew : ∑ p ∈ T₀, (x_k - (p : ℝ)) = ∑ j ∈ Finset.range n₀, g j := by
        calc ∑ p ∈ T₀, (x_k - (p : ℝ))
            = ∑ p ∈ Finset.univ.map emb.toEmbedding, (x_k - (p : ℝ)) := by
                rw [Finset.map_orderEmbOfFin_univ T₀ hT₀_card]
          _ = ∑ i : Fin n₀, (x_k - ((emb i : ℕ) : ℝ)) := Finset.sum_map _ _ _
          _ = ∑ i : Fin n₀, g i.1 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [g, i.isLt]
          _ = ∑ j ∈ Finset.range n₀, g j := Fin.sum_univ_eq_sum_range g n₀
      rw [hrew]
      have hrefl : ∑ i ∈ Finset.range n₀, (i : ℝ) = ∑ j ∈ Finset.range n₀, ((n₀ - 1 - j : ℕ) : ℝ) := by
        conv_lhs => rw [← Finset.sum_range_reflect (fun i => (i : ℝ)) n₀]
      refine (sum_range_cast_ge_sq_div_four hn₀_ge2).trans ?_
      rw [hrefl]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_lt : j < n₀ := Finset.mem_range.mp hj
      simp only [g, hj_lt, ↓reduceDIte]
      have hgap_nat : ∀ d : ℕ, (hd : j + d < n₀) → emb ⟨j, hj_lt⟩ + d ≤ emb ⟨j + d, hd⟩ := by
        intro d
        induction d with
        | zero =>
          intro _
          simp
        | succ d ih =>
          intro hds
          have hd : j + d < n₀ := Nat.lt_of_succ_lt hds
          have hprev := ih hd
          have hstrict : emb ⟨j + d, hd⟩ < emb ⟨j + (d + 1), hds⟩ :=
            emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (j + d)))
          omega
      have htop_lt : j + (n₀ - 1 - j) < n₀ := by omega
      have hle_top := hgap_nat (n₀ - 1 - j) htop_lt
      have htop_mem : emb ⟨j + (n₀ - 1 - j), htop_lt⟩ ∈ T₀ :=
        Finset.orderEmbOfFin_mem T₀ hT₀_card _
      have htop_V := (Finset.mem_sdiff.mp (hT₀_sub htop_mem)).1
      have htop_fl : emb ⟨j + (n₀ - 1 - j), htop_lt⟩ ≤ ⌊x_k⌋₊ := (Nat.mem_primesLE.mp htop_V).1
      have hnat_le : emb ⟨j, hj_lt⟩ + (n₀ - 1 - j) ≤ ⌊x_k⌋₊ := hle_top.trans htop_fl
      have hcast_le : ((emb ⟨j, hj_lt⟩ : ℕ) : ℝ) + ((n₀ - 1 - j : ℕ) : ℝ) ≤ (⌊x_k⌋₊ : ℝ) := by
        exact_mod_cast hnat_le
      have hfl_le : (⌊x_k⌋₊ : ℝ) ≤ x_k := Nat.floor_le (by linarith)
      linarith
    have hben_lb :
        (ε / x_k) * ((n₀ : ℝ) ^ (2 : ℕ) / 4) ≤ benefit ε A := by
      calc (ε / x_k) * ((n₀ : ℝ) ^ (2 : ℕ) / 4)
          ≤ (ε / x_k) * ∑ p ∈ T₀, (x_k - (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_spacing (by positivity)
        _ = ∑ p ∈ T₀, (ε / x_k) * (x_k - (p : ℝ)) := Finset.mul_sum _ _ _
        _ ≤ ∑ p ∈ T₀, (localGain ε p (optExp ε p) - localGain ε p (A.factorization p)) :=
            Finset.sum_le_sum hpt_def
        _ ≤ benefit ε A := sum_prime_deficits_le_benefit hε A hT₀_primes
    have hn₀_sq : 100 * (x_k * Real.log x) < (n₀ : ℝ) ^ (2 : ℕ) := by
      have h1 : (10 * Real.sqrt (x_k * Real.log x)) ^ (2 : ℕ) < (n₀ : ℝ) ^ (2 : ℕ) :=
        pow_lt_pow_left₀ hn₀_gt (by positivity) (by decide)
      rwa [mul_pow, Real.sq_sqrt (by positivity), show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num] at h1
    have h25log2 : 25 * Real.log 2 < (ε / x_k) * ((n₀ : ℝ) ^ (2 : ℕ) / 4) := by
      rw [hε_eq]
      have hxk_ne : x_k ≠ 0 := by linarith
      have hlogx_ne : Real.log x ≠ 0 := by linarith
      have h1 :
          (Real.log 2 / Real.log x / x_k) * ((100 * (x_k * Real.log x)) / 4) =
            25 * Real.log 2 := by
        field_simp [hxk_ne, hlogx_ne]
        ring
      have h2 :
          (Real.log 2 / Real.log x / x_k) * ((100 * (x_k * Real.log x)) / 4) <
            (Real.log 2 / Real.log x / x_k) * ((n₀ : ℝ) ^ (2 : ℕ) / 4) := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        linarith
      linarith
    have hlog2_gt : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    linarith

/-! ### 2. Zero-Benefit Tie-Toggling Envelope (`IsZeroBenefit`) -/

theorem optExp_anti_eps {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (p : ℕ) :
    optExp ε₂ p ≤ optExp ε₁ p := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le h12
  rcases lt_or_ge p 2 with hp | hp2
  · interval_cases p
    · simp [optExp, Real.zero_rpow hε₁.ne', Real.zero_rpow hε₂.ne']
    · simp [optExp]
  · unfold optExp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    have hr : (p : ℝ) ^ ε₁ ≤ (p : ℝ) ^ ε₂ := Real.rpow_le_rpow_of_exponent_le hp1 h12
    have hd1 : 0 < (p : ℝ) ^ ε₁ - 1 := rpow_sub_one_pos hε₁ hp2
    exact Nat.floor_mono (one_div_le_one_div_of_le hd1 (by linarith))

theorem sigma_zero_superiorHCN_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h12 : ε₁ ≤ ε₂) :
    σ 0 (superiorHCN ε₂) ≤ σ 0 (superiorHCN ε₁) := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le h12
  set S := Nat.primesLE ⌊(2 : ℝ) ^ (1 / ε₁)⌋₊
  have hfl : ⌊(2 : ℝ) ^ (1 / ε₂)⌋₊ ≤ ⌊(2 : ℝ) ^ (1 / ε₁)⌋₊ :=
    Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le one_lt_two.le (one_div_le_one_div_of_le hε₁ h12))
  have hsub2 : (superiorHCN ε₂).primeFactors ⊆ S := by
    rw [primeFactors_superiorHCN hε₂]
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hfl, hp.2⟩
  have hsub1 : (superiorHCN ε₁).primeFactors ⊆ S := by
    rw [primeFactors_superiorHCN hε₁]
  rw [sigma_zero_eq_prod_of_primeFactors_subset (superiorHCN_pos ε₂).ne' hsub2,
      sigma_zero_eq_prod_of_primeFactors_subset (superiorHCN_pos ε₁).ne' hsub1]
  refine Finset.prod_le_prod fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
  rw [factorization_superiorHCN_of_prime hε₂ hp_prime,
      factorization_superiorHCN_of_prime hε₁ hp_prime]
  exact Nat.add_le_add_right (optExp_anti_eps hε₁ h12 p) 1

theorem sigma_zero_superiorHCN_one : σ 0 (superiorHCN 1) = 2 := by
  have hfl : ⌊(2 : ℝ) ^ (1 / (1 : ℝ))⌋₊ = 2 := by norm_num
  have hprimes2 : Nat.primesLE 2 = {2} := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_singleton]
    constructor
    · rintro ⟨hp2, hp⟩
      have := hp.two_le
      omega
    · rintro rfl
      exact ⟨le_rfl, Nat.prime_two⟩
  have hopt : optExp 1 2 = 1 := by
    unfold optExp
    norm_num
  have hsup : superiorHCN 1 = 2 := by
    unfold superiorHCN
    rw [hfl, hprimes2, Finset.prod_singleton, hopt, pow_one]
  rw [hsup]
  decide

/-- A positive integer `N_star` is a *zero-benefit tie-variant* of `superiorHCN ε` if it achieves
`benefit ε N_star = 0` by keeping every non-tied prime at `optExp ε p` and toggling only primes
where `(p : ℝ) ^ ε = (optExp ε p + 1) / optExp ε p` between `optExp ε p` and `optExp ε p - 1`. -/
def IsZeroBenefit (ε : ℝ) (N_star : ℕ) : Prop :=
  1 ≤ N_star ∧
  benefit ε N_star = 0 ∧
  ∀ p : ℕ, p.Prime →
    N_star.factorization p = optExp ε p ∨
      (1 ≤ optExp ε p ∧ N_star.factorization p = optExp ε p - 1 ∧
        (p : ℝ) ^ ε = ((optExp ε p : ℝ) + 1) / (optExp ε p : ℝ))

theorem isZeroBenefit_of_factorization {ε : ℝ} (_hε : 0 < ε) {N_star : ℕ} (hN : 1 ≤ N_star)
    (hfac : ∀ p : ℕ, p.Prime →
      N_star.factorization p = optExp ε p ∨
        (1 ≤ optExp ε p ∧ N_star.factorization p = optExp ε p - 1 ∧
          (p : ℝ) ^ ε = ((optExp ε p : ℝ) + 1) / (optExp ε p : ℝ))) :
    IsZeroBenefit ε N_star := by
  refine ⟨hN, ?_, hfac⟩
  unfold benefit
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp_prime : p.Prime := prime_of_mem_activePrimes hp
  rcases hfac p hp_prime with heq | ⟨ha1, hsub1, hrpow⟩
  · rw [heq, sub_self]
  · set a := optExp ε p
    rw [hsub1]
    have hstep := localGain_succ_sub ε p (a - 1)
    rw [show (a - 1) + 1 = a by omega] at hstep
    have hc1 : ((a - 1 : ℕ) : ℝ) + 2 = (a : ℝ) + 1 := by
      rw [Nat.cast_sub ha1]; push_cast; ring
    have hc2 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
      rw [Nat.cast_sub ha1]; push_cast; ring
    rw [hc1, hc2] at hstep
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hlog_eq : Real.log (((a : ℝ) + 1) / (a : ℝ)) = ε * Real.log (p : ℝ) := by
      rw [← hrpow, Real.log_rpow hp_pos]
    linarith

theorem isZeroBenefit_superiorHCN {ε : ℝ} (hε : 0 < ε) : IsZeroBenefit ε (superiorHCN ε) :=
  isZeroBenefit_of_factorization hε (one_le_superiorHCN ε) fun _ hp =>
    Or.inl (factorization_superiorHCN_of_prime hε hp)

theorem IsZeroBenefit.not_dvd_of_gt_x {ε : ℝ} (hε : 0 < ε) {N_star : ℕ}
    (h : IsZeroBenefit ε N_star) {p : ℕ} (hp : p.Prime)
    (hgt : (2 : ℝ) ^ (1 / ε) < (p : ℝ)) : ¬ p ∣ N_star := by
  have hopt : optExp ε p = 0 := optExp_eq_zero_of_rpow_lt hε hgt
  have hfac0 : N_star.factorization p = 0 := by
    rcases h.2.2 p hp with heq | ⟨ha1, _, _⟩
    · exact heq.trans hopt
    · omega
  rw [hp.dvd_iff_one_le_factorization (Nat.pos_iff_ne_zero.mp h.1)]
  omega

theorem IsZeroBenefit.factorization_eq_one_of_between {ε : ℝ} (hε : 0 < ε) {N_star : ℕ}
    (h : IsZeroBenefit ε N_star) {p : ℕ} (hp : p.Prime)
    (hlow : layerScale ε 2 < (p : ℝ)) (hhigh : (p : ℝ) < (2 : ℝ) ^ (1 / ε)) :
    N_star.factorization p = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hr_low : (3 / 2 : ℝ) < (p : ℝ) ^ ε := by
    calc (3 / 2 : ℝ) = (((2 : ℝ) + 1) / (2 : ℝ)) := by norm_num
      _ = (layerScale ε 2) ^ ε := (layerScale_rpow_eps hε (by decide)).symm
      _ < (p : ℝ) ^ ε := Real.rpow_lt_rpow (layerScale_pos (by decide)).le hlow hε
  have hr_high : (p : ℝ) ^ ε < 2 := by
    calc (p : ℝ) ^ ε < ((2 : ℝ) ^ (1 / ε)) ^ ε :=
          Real.rpow_lt_rpow hp_pos.le hhigh hε
      _ = 2 := by
          rw [← Real.rpow_mul two_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one]
  have h1_le : 1 ≤ optExp ε p :=
    (le_optExp_iff_rpow_le hε hp.two_le le_rfl).mpr (by norm_num; linarith)
  have hnot_2 : ¬ (2 ≤ optExp ε p) := by
    rw [le_optExp_iff_rpow_le hε hp.two_le (by decide)]
    norm_num
    linarith
  have hopt1 : optExp ε p = 1 := by omega
  rcases h.2.2 p hp with heq | ⟨_, _, hrpow⟩
  · exact heq.trans hopt1
  · rw [hopt1] at hrpow
    norm_num at hrpow
    linarith

theorem IsZeroBenefit.factorization_eq_two_of_between {ε : ℝ} (hε : 0 < ε) {N_star : ℕ}
    (h : IsZeroBenefit ε N_star) {p : ℕ} (hp : p.Prime)
    (hlow : layerScale ε 3 < (p : ℝ)) (hhigh : (p : ℝ) < layerScale ε 2) :
    N_star.factorization p = 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hr_low : (4 / 3 : ℝ) < (p : ℝ) ^ ε := by
    calc (4 / 3 : ℝ) = (((3 : ℝ) + 1) / (3 : ℝ)) := by norm_num
      _ = (layerScale ε 3) ^ ε := (layerScale_rpow_eps hε (by decide)).symm
      _ < (p : ℝ) ^ ε := Real.rpow_lt_rpow (layerScale_pos (by decide)).le hlow hε
  have hr_high : (p : ℝ) ^ ε < 3 / 2 := by
    calc (p : ℝ) ^ ε < (layerScale ε 2) ^ ε :=
          Real.rpow_lt_rpow hp_pos.le hhigh hε
      _ = 3 / 2 := by
          have := layerScale_rpow_eps hε (k := 2) (by decide)
          norm_num at this ⊢
          exact this
  have h2_le : 2 ≤ optExp ε p :=
    (le_optExp_iff_rpow_le hε hp.two_le (by decide)).mpr (by norm_num; linarith)
  have hnot_3 : ¬ (3 ≤ optExp ε p) := by
    rw [le_optExp_iff_rpow_le hε hp.two_le (by decide)]
    norm_num
    linarith
  have hopt2 : optExp ε p = 2 := by omega
  rcases h.2.2 p hp with heq | ⟨_, _, hrpow⟩
  · exact heq.trans hopt2
  · rw [hopt2] at hrpow
    norm_num at hrpow
    linarith

theorem IsZeroBenefit.one_le_factorization_of_lt_x {ε : ℝ} (hε : 0 < ε) {N_star : ℕ}
    (h : IsZeroBenefit ε N_star) {p : ℕ} (hp : p.Prime)
    (hlt : (p : ℝ) < (2 : ℝ) ^ (1 / ε)) :
    1 ≤ N_star.factorization p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hr_high : (p : ℝ) ^ ε < 2 := by
    calc (p : ℝ) ^ ε < ((2 : ℝ) ^ (1 / ε)) ^ ε :=
          Real.rpow_lt_rpow hp_pos.le hlt hε
      _ = 2 := by
          rw [← Real.rpow_mul two_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one]
  have h1_le : 1 ≤ optExp ε p :=
    (le_optExp_iff_rpow_le hε hp.two_le le_rfl).mpr (by norm_num; linarith)
  rcases h.2.2 p hp with heq | ⟨_, hsub1, hrpow⟩
  · omega
  · rcases eq_or_lt_of_le h1_le with heq1 | hgt1
    · rw [← heq1] at hrpow
      norm_num at hrpow
      linarith
    · omega

theorem IsZeroBenefit.le_of_sigma_zero_le {ε : ℝ} (hε : 0 < ε) {N_star M : ℕ}
    (h : IsZeroBenefit ε N_star) (hM : 1 ≤ M) (hσ : σ 0 N_star ≤ σ 0 M) :
    N_star ≤ M := by
  have hbenM := benefit_nonneg hε M
  have hben0 := h.2.1
  rw [benefit_eq_log_objective_sub hε hM] at hbenM
  rw [benefit_eq_log_objective_sub hε h.1] at hben0
  have hlogσ : Real.log (σ 0 N_star : ℝ) ≤ Real.log (σ 0 M : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (sigma_zero_pos h.1)) (Nat.cast_le.mpr hσ)
  have hmul_log : ε * Real.log (N_star : ℝ) ≤ ε * Real.log (M : ℝ) := by linarith
  have hlog_le : Real.log (N_star : ℝ) ≤ Real.log (M : ℝ) :=
    le_of_mul_le_mul_left hmul_log hε
  have hreal_le : (N_star : ℝ) ≤ (M : ℝ) := by
    rw [← Real.exp_log (Nat.cast_pos.mpr h.1), ← Real.exp_log (Nat.cast_pos.mpr hM)]
    exact Real.exp_le_exp.mpr hlog_le
  exact Nat.cast_le.mp hreal_le

theorem IsZeroBenefit.x_le_ten_mul_log {ε : ℝ} (hε : 0 < ε) {N_star : ℕ}
    (h : IsZeroBenefit ε N_star) (hx : 6000000 ≤ (2 : ℝ) ^ (1 / ε)) :
    (2 : ℝ) ^ (1 / ε) ≤ 10 * Real.log (N_star : ℝ) := by
  set x : ℝ := (2 : ℝ) ^ (1 / ε)
  have hx10 : 600000 ≤ x / 10 := by linarith
  have hcheb := sum_log_primesInIoc_five_mul_ge hx10
  rw [show 5 * (x / 10) = x / 2 by ring] at hcheb
  have hsub : primesInIoc (x / 10) (x / 2) ⊆ N_star.primeFactors := by
    intro p hp
    obtain ⟨hp_prime, _, hple⟩ := (mem_primesInIoc (by linarith) (by linarith)).mp hp
    have hfac1 : 1 ≤ N_star.factorization p :=
      h.one_le_factorization_of_lt_x hε hp_prime (by linarith)
    exact Nat.mem_primeFactors.mpr
      ⟨hp_prime,
        (hp_prime.dvd_iff_one_le_factorization (Nat.pos_iff_ne_zero.mp h.1)).mpr hfac1,
        Nat.pos_iff_ne_zero.mp h.1⟩
  have hsum_le :
      ∑ p ∈ primesInIoc (x / 10) (x / 2), Real.log (p : ℝ) ≤ Real.log (N_star : ℝ) := by
    rw [log_nat_eq_sum_primeFactors h.1]
    calc ∑ p ∈ primesInIoc (x / 10) (x / 2), Real.log (p : ℝ)
        ≤ ∑ p ∈ primesInIoc (x / 10) (x / 2),
            (N_star.factorization p : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp_prime, _, hple⟩ := (mem_primesInIoc (by linarith) (by linarith)).mp hp
          have hfac1 : (1 : ℝ) ≤ (N_star.factorization p : ℝ) :=
            Nat.one_le_cast.mpr (h.one_le_factorization_of_lt_x hε hp_prime (by linarith))
          have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_le)
          nlinarith
      _ ≤ ∑ p ∈ N_star.primeFactors,
            (N_star.factorization p : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          exact mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_le))
  linarith

private theorem factorization_prod_primes_eq_ite {S : Finset ℕ}
    (hprime : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q₀ S hq₀ ih =>
    have hq₀_prime : q₀.Prime := hprime q₀ (Finset.mem_insert_self q₀ S)
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ S, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hS_prime q hq).ne_zero
    rw [Finset.prod_insert hq₀, Nat.factorization_mul hq₀_prime.ne_zero hprod_ne,
      Finsupp.add_apply, ih hS_prime]
    by_cases hpq : p = q₀
    · subst hpq
      simp [hq₀, hq₀_prime.factorization_self]
    · have h0 : q₀.factorization p = 0 := by
        rw [hq₀_prime.factorization, Finsupp.single_apply]
        simp [Ne.symm hpq]
      simp [Finset.mem_insert, hpq, h0]

/-- **Elementary Tie-Toggling Existence Theorem (Bypassing Six/Four Exponentials):**
For every divisor target `D ≥ 2`, there exist a parameter `ε₀ ∈ (0, 1)` and a zero-benefit
tie-variant `N_star` of `superiorHCN ε₀` such that `D < σ 0 (superiorHCN ε₀)` and
`σ 0 N_star ≤ D < 2 * σ 0 N_star`. -/
theorem exists_zeroBenefit_for_divisor_target (D : ℕ) (hD : 2 ≤ D) :
    ∃ (ε₀ : ℝ) (N_star : ℕ),
      0 < ε₀ ∧ ε₀ < 1 ∧
      D < σ 0 (superiorHCN ε₀) ∧
      IsZeroBenefit ε₀ N_star ∧
      σ 0 N_star ≤ D ∧ D < 2 * σ 0 N_star := by
  classical
  let ε_low : ℝ := critEps 2 D
  have hD1 : 1 ≤ D := by omega
  have hε_low_pos : 0 < ε_low := critEps_pos le_rfl hD1
  have hD_le_opt2 : D ≤ optExp ε_low 2 :=
    (le_optExp_iff_le_critEps hε_low_pos le_rfl hD1).mpr le_rfl
  let B_D : ℕ := ⌊(2 : ℝ) ^ (1 / ε_low)⌋₊
  have h2_le_BD : 2 ≤ B_D := le_cutoff_of_optExp_pos hε_low_pos (lt_of_lt_of_le hD1 hD_le_opt2)
  have hD_lt_low : D < σ 0 (superiorHCN ε_low) := by
    have h2_mem : 2 ∈ (superiorHCN ε_low).primeFactors := by
      rw [primeFactors_superiorHCN hε_low_pos, Nat.mem_primesLE]
      exact ⟨h2_le_BD, Nat.prime_two⟩
    rw [sigma_zero_eq_prod_factorization (superiorHCN_pos ε_low).ne',
      ← Finset.mul_prod_erase _ _ h2_mem,
      factorization_superiorHCN_of_prime hε_low_pos Nat.prime_two]
    have hrest_pos :
        1 ≤ ∏ p ∈ (superiorHCN ε_low).primeFactors.erase 2,
              ((superiorHCN ε_low).factorization p + 1) :=
      Finset.one_le_prod fun _ _ => Nat.succ_pos _
    have hmul : D + 1 ≤ (optExp ε_low 2 + 1) *
        ∏ p ∈ (superiorHCN ε_low).primeFactors.erase 2,
          ((superiorHCN ε_low).factorization p + 1) := by
      calc D + 1 ≤ (optExp ε_low 2 + 1) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hrest_pos
    omega
  let box : Finset (ℕ × ℕ) := Nat.primesLE B_D ×ˢ Finset.Icc 1 D
  let E_D : Finset ℝ := box.image (fun pk => critEps pk.1 pk.2)
  have hlow_mem_ED : ε_low ∈ E_D := by
    refine Finset.mem_image.mpr ⟨(2, D), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨h2_le_BD, Nat.prime_two⟩,
      Finset.mem_Icc.mpr ⟨hD1, le_rfl⟩⟩
  have hone_mem_ED : (1 : ℝ) ∈ E_D := by
    refine Finset.mem_image.mpr ⟨(2, 1), ?_, critEps_two_one⟩
    exact Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨h2_le_BD, Nat.prime_two⟩,
      Finset.mem_Icc.mpr ⟨le_rfl, hD1⟩⟩
  have hED_le_one : ∀ e ∈ E_D, e ≤ 1 := by
    intro e he
    obtain ⟨⟨p, k⟩, hpk, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hpB, hkI⟩ := Finset.mem_product.mp hpk
    exact critEps_le_one (Nat.prime_of_mem_primesLE hpB).two_le (Finset.mem_Icc.mp hkI).1
  let E_D_gt : Finset ℝ := E_D.filter (fun ε => D < σ 0 (superiorHCN ε))
  have hlow_mem_gt : ε_low ∈ E_D_gt := Finset.mem_filter.mpr ⟨hlow_mem_ED, hD_lt_low⟩
  let ε₀ : ℝ := E_D_gt.max' ⟨ε_low, hlow_mem_gt⟩
  have hε₀_mem_gt : ε₀ ∈ E_D_gt := Finset.max'_mem E_D_gt ⟨ε_low, hlow_mem_gt⟩
  have hε₀_mem_ED : ε₀ ∈ E_D := (Finset.mem_filter.mp hε₀_mem_gt).1
  have hD_lt_ε₀ : D < σ 0 (superiorHCN ε₀) := (Finset.mem_filter.mp hε₀_mem_gt).2
  have hlow_le_ε₀ : ε_low ≤ ε₀ := Finset.le_max' E_D_gt ε_low hlow_mem_gt
  have hε₀_pos : 0 < ε₀ := hε_low_pos.trans_le hlow_le_ε₀
  have hε₀_lt_one : ε₀ < 1 := by
    have hle1 : ε₀ ≤ 1 := hED_le_one ε₀ hε₀_mem_ED
    rcases eq_or_lt_of_le hle1 with heq1 | hlt1
    · exfalso
      rw [heq1, sigma_zero_superiorHCN_one] at hD_lt_ε₀
      omega
    · exact hlt1
  let E_D_above : Finset ℝ := E_D.filter (fun ε => ε₀ < ε)
  have hone_mem_above : (1 : ℝ) ∈ E_D_above :=
    Finset.mem_filter.mpr ⟨hone_mem_ED, hε₀_lt_one⟩
  let ε₁ : ℝ := E_D_above.min' ⟨1, hone_mem_above⟩
  have hε₁_mem_above : ε₁ ∈ E_D_above := Finset.min'_mem E_D_above ⟨1, hone_mem_above⟩
  have hε₁_mem_ED : ε₁ ∈ E_D := (Finset.mem_filter.mp hε₁_mem_above).1
  have hε₀_lt_ε₁ : ε₀ < ε₁ := (Finset.mem_filter.mp hε₁_mem_above).2
  have hε₁_pos : 0 < ε₁ := hε₀_pos.trans hε₀_lt_ε₁
  have hσ_ε₁_le_D : σ 0 (superiorHCN ε₁) ≤ D := by
    by_contra! hgt
    have hmem : ε₁ ∈ E_D_gt := Finset.mem_filter.mpr ⟨hε₁_mem_ED, hgt⟩
    have := Finset.le_max' E_D_gt ε₁ hmem
    linarith
  -- Characterize `optExp ε₁ p` relative to `optExp ε₀ p` for every prime `p`
  have hfl_ε₀_BD : ⌊(2 : ℝ) ^ (1 / ε₀)⌋₊ ≤ B_D :=
    Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le one_lt_two.le
        (one_div_le_one_div_of_le hε_low_pos hlow_le_ε₀))
  have hprime_step :
      ∀ p : ℕ, p.Prime →
        (optExp ε₁ p = optExp ε₀ p) ∨
          (p ∈ Nat.primesLE B_D ∧ 1 ≤ optExp ε₀ p ∧ optExp ε₁ p = optExp ε₀ p - 1 ∧
            (p : ℝ) ^ ε₀ = ((optExp ε₀ p : ℝ) + 1) / (optExp ε₀ p : ℝ)) := by
    intro p hp
    set a := optExp ε₀ p
    have hle_a : optExp ε₁ p ≤ a := optExp_anti_eps hε₀_pos hε₀_lt_ε₁.le p
    rcases eq_or_ne a 0 with ha0 | ha_ne0
    · left; omega
    · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha_ne0
      have hp_BD : p ≤ B_D := (le_cutoff_of_optExp_pos hε₀_pos ha1).trans hfl_ε₀_BD
      have hp_mem_BD : p ∈ Nat.primesLE B_D := Nat.mem_primesLE.mpr ⟨hp_BD, hp⟩
      have hε₀_le_crit : ε₀ ≤ critEps p a :=
        (le_optExp_iff_le_critEps hε₀_pos hp.two_le ha1).mp le_rfl
      have ha_le_D : a ≤ D := by
        have hcrit_le_2 : critEps p a ≤ critEps 2 a := by
          unfold critEps
          have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
          have hnum_pos : 0 < Real.log (((a : ℝ) + 1) / (a : ℝ)) :=
            Real.log_pos (by rw [one_lt_div ha_pos]; linarith)
          exact div_le_div_of_nonneg_left hnum_pos.le (Real.log_pos one_lt_two)
            (Real.log_le_log two_pos (by exact_mod_cast hp.two_le))
        have h2D_le_2a : critEps 2 D ≤ critEps 2 a :=
          hlow_le_ε₀.trans (hε₀_le_crit.trans hcrit_le_2)
        unfold critEps at h2D_le_2a
        have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
        have hlog_le :
            Real.log (((D : ℝ) + 1) / (D : ℝ)) ≤ Real.log (((a : ℝ) + 1) / (a : ℝ)) :=
          (div_le_div_iff_of_pos_right hlog2_pos).mp h2D_le_2a
        have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
        have hfrac_le : ((D : ℝ) + 1) / (D : ℝ) ≤ ((a : ℝ) + 1) / (a : ℝ) :=
          (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
        have hmul_le : ((D : ℝ) + 1) * (a : ℝ) ≤ ((a : ℝ) + 1) * (D : ℝ) :=
          (div_le_div_iff₀ hD_pos ha_pos).mp hfrac_le
        have hreal_le : (a : ℝ) ≤ (D : ℝ) := by linarith
        exact Nat.cast_le.mp hreal_le
      have hcrit_mem_ED : critEps p a ∈ E_D := by
        refine Finset.mem_image.mpr ⟨(p, a), ?_, rfl⟩
        exact Finset.mem_product.mpr ⟨hp_mem_BD, Finset.mem_Icc.mpr ⟨ha1, ha_le_D⟩⟩
      rcases lt_or_eq_of_le hε₀_le_crit with hlt_crit | heq_crit
      · left
        have hmem_ab : critEps p a ∈ E_D_above :=
          Finset.mem_filter.mpr ⟨hcrit_mem_ED, hlt_crit⟩
        have hε₁_le : ε₁ ≤ critEps p a := Finset.min'_le E_D_above _ hmem_ab
        have ha_le_1 : a ≤ optExp ε₁ p :=
          (le_optExp_iff_le_critEps hε₁_pos hp.two_le ha1).mpr hε₁_le
        omega
      · right
        have hrpow := rpow_eq_of_eq_critEps hp.two_le ha1 heq_crit
        have hnot_a : ¬ (a ≤ optExp ε₁ p) := by
          rw [le_optExp_iff_le_critEps hε₁_pos hp.two_le ha1]
          linarith
        rcases eq_or_lt_of_le ha1 with ha_eq1 | ha_gt1
        · refine ⟨hp_mem_BD, ha1, ?_, hrpow⟩
          omega
        · have ham1_pos : 1 ≤ a - 1 := by omega
          have hcrit_m1_mem : critEps p (a - 1) ∈ E_D := by
            refine Finset.mem_image.mpr ⟨(p, a - 1), ?_, rfl⟩
            exact Finset.mem_product.mpr ⟨hp_mem_BD, Finset.mem_Icc.mpr ⟨ham1_pos, by omega⟩⟩
          have hcrit_lt_m1 : critEps p a < critEps p (a - 1) := by
            unfold critEps
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
            refine div_lt_div_of_pos_right ?_ (Real.log_pos hp1)
            have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
            have ham1_rpos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr ham1_pos
            refine Real.log_lt_log (by positivity) ?_
            rw [div_lt_div_iff₀ ha_pos ham1_rpos]
            have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
              rw [Nat.cast_sub ha1]; push_cast; rfl
            rw [hcast]
            nlinarith
          have hmem_ab : critEps p (a - 1) ∈ E_D_above :=
            Finset.mem_filter.mpr ⟨hcrit_m1_mem, heq_crit.trans_lt hcrit_lt_m1⟩
          have hε₁_le : ε₁ ≤ critEps p (a - 1) := Finset.min'_le E_D_above _ hmem_ab
          have ham1_le : a - 1 ≤ optExp ε₁ p :=
            (le_optExp_iff_le_critEps hε₁_pos hp.two_le ham1_pos).mpr hε₁_le
          exact ⟨hp_mem_BD, ha1, by omega, hrpow⟩
  -- Toggle the tied primes `T = {p ∈ primesLE B_D | optExp ε₁ p ≠ optExp ε₀ p}` one by one
  let N₁ : ℕ := superiorHCN ε₁
  have hN₁_pos : 0 < N₁ := superiorHCN_pos ε₁
  let T : Finset ℕ := (Nat.primesLE B_D).filter (fun p => optExp ε₁ p ≠ optExp ε₀ p)
  have hT_prime : ∀ p ∈ T, p.Prime := fun p hp =>
    Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hT_spec : ∀ p ∈ T,
      1 ≤ optExp ε₀ p ∧ optExp ε₁ p = optExp ε₀ p - 1 ∧
        (p : ℝ) ^ ε₀ = ((optExp ε₀ p : ℝ) + 1) / (optExp ε₀ p : ℝ) := by
    intro p hp
    have hp_neq : optExp ε₁ p ≠ optExp ε₀ p := (Finset.mem_filter.mp hp).2
    rcases hprime_step p (hT_prime p hp) with heq | ⟨_, ha1, hsub1, hrpow⟩
    · exact (hp_neq heq).elim
    · exact ⟨ha1, hsub1, hrpow⟩
  have hNS_pos : ∀ S : Finset ℕ, S ⊆ T → 0 < N₁ * ∏ q ∈ S, q := fun S hST =>
    Nat.mul_pos hN₁_pos (Finset.prod_pos fun q hq => (hT_prime q (hST hq)).pos)
  have hNS_fac : ∀ (S : Finset ℕ), S ⊆ T → ∀ p : ℕ, p.Prime →
      (N₁ * ∏ q ∈ S, q).factorization p =
        optExp ε₁ p + (if p ∈ S then 1 else 0) := by
    intro S hST p hp
    have hprod_ne : (∏ q ∈ S, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hT_prime q (hST hq)).ne_zero
    rw [Nat.factorization_mul hN₁_pos.ne' hprod_ne, Finsupp.add_apply,
      factorization_superiorHCN_of_prime hε₁_pos hp,
      factorization_prod_primes_eq_ite (fun q hq => hT_prime q (hST hq)) p]
  have hNS_zeroBen : ∀ S : Finset ℕ, S ⊆ T → IsZeroBenefit ε₀ (N₁ * ∏ q ∈ S, q) := by
    intro S hST
    refine isZeroBenefit_of_factorization hε₀_pos (hNS_pos S hST) fun p hp => ?_
    rw [hNS_fac S hST p hp]
    by_cases hpS : p ∈ S
    · left
      simp only [hpS, ↓reduceIte]
      have ⟨ha1, hsub1, _⟩ := hT_spec p (hST hpS)
      omega
    · simp only [hpS, ↓reduceIte, add_zero]
      rcases hprime_step p hp with heq | ⟨_, ha1, hsub1, hrpow⟩
      · exact Or.inl heq
      · exact Or.inr ⟨ha1, hsub1, hrpow⟩
  have hNT_eq : N₁ * ∏ q ∈ T, q = superiorHCN ε₀ := by
    refine Nat.factorization_inj (hNS_pos T Subset.rfl).ne' (superiorHCN_pos ε₀).ne' ?_
    ext p
    by_cases hp : p.Prime
    · rw [hNS_fac T Subset.rfl p hp, factorization_superiorHCN_of_prime hε₀_pos hp]
      by_cases hpT : p ∈ T
      · simp only [hpT, ↓reduceIte]
        have ⟨ha1, hsub1, _⟩ := hT_spec p hpT
        omega
      · simp only [hpT, ↓reduceIte, add_zero]
        rcases hprime_step p hp with heq | ⟨hp_mem_BD, _, hsub1, _⟩
        · exact heq
        · exfalso
          apply hpT
          refine Finset.mem_filter.mpr ⟨hp_mem_BD, ?_⟩
          have ⟨ha1, _, _⟩ := (by
            rcases hprime_step p hp with h1 | h2
            · omega
            · exact ⟨h2.2.1, h2.2.2.1, h2.2.2.2⟩ :
              1 ≤ optExp ε₀ p ∧ optExp ε₁ p = optExp ε₀ p - 1 ∧
                (p : ℝ) ^ ε₀ = ((optExp ε₀ p : ℝ) + 1) / (optExp ε₀ p : ℝ))
          omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hstep_two_mul : ∀ (S : Finset ℕ) (p₀ : ℕ), S ⊆ T → p₀ ∈ T → p₀ ∉ S →
      σ 0 (N₁ * ∏ q ∈ insert p₀ S, q) ≤ 2 * σ 0 (N₁ * ∏ q ∈ S, q) := by
    intro S p₀ hST hp₀T hp₀S
    have hp₀_prime : p₀.Prime := hT_prime p₀ hp₀T
    have ⟨ha1, hsub1, _⟩ := hT_spec p₀ hp₀T
    have hm_ne : (N₁ * ∏ q ∈ S, q) ≠ 0 := (hNS_pos S hST).ne'
    have hfac_p₀ : (N₁ * ∏ q ∈ S, q).factorization p₀ = optExp ε₀ p₀ - 1 := by
      rw [hNS_fac S hST p₀ hp₀_prime]
      simp [hp₀S, hsub1]
    have hins_eq : N₁ * ∏ q ∈ insert p₀ S, q = (N₁ * ∏ q ∈ S, q) * p₀ ^ 1 := by
      rw [Finset.prod_insert hp₀S, pow_one]
      ring
    have hmul_id := mul_sigma_zero_mul_prime_pow hm_ne hp₀_prime 1
    rw [hfac_p₀, ← hins_eq, show optExp ε₀ p₀ - 1 + 1 = optExp ε₀ p₀ by omega] at hmul_id
    have hle_mul :
        optExp ε₀ p₀ * σ 0 (N₁ * ∏ q ∈ insert p₀ S, q) ≤
          optExp ε₀ p₀ * (2 * σ 0 (N₁ * ∏ q ∈ S, q)) := by
      rw [hmul_id]
      calc (optExp ε₀ p₀ + 1) * σ 0 (N₁ * ∏ q ∈ S, q)
          ≤ (2 * optExp ε₀ p₀) * σ 0 (N₁ * ∏ q ∈ S, q) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = optExp ε₀ p₀ * (2 * σ 0 (N₁ * ∏ q ∈ S, q)) := by ring
    exact Nat.le_of_mul_le_mul_left hle_mul ha1
  have hind : ∀ U : Finset ℕ, U ⊆ T →
      σ 0 (N₁ * ∏ q ∈ U, q) ≤ D ∨
        ∃ S : Finset ℕ, S ⊆ U ∧
          σ 0 (N₁ * ∏ q ∈ S, q) ≤ D ∧ D < 2 * σ 0 (N₁ * ∏ q ∈ S, q) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      left
      simpa using hσ_ε₁_le_D
    | @insert p₀ U hp₀U ih =>
      intro hinsT
      have hUT : U ⊆ T := (Finset.subset_insert p₀ U).trans hinsT
      have hp₀T : p₀ ∈ T := hinsT (Finset.mem_insert_self p₀ U)
      rcases ih hUT with hleD | ⟨S, hSU, hSD1, hSD2⟩
      · rcases le_or_gt (σ 0 (N₁ * ∏ q ∈ insert p₀ U, q)) D with hins_le | hins_gt
        · exact Or.inl hins_le
        · right
          refine ⟨U, Finset.subset_insert p₀ U, hleD, ?_⟩
          exact hins_gt.trans_le (hstep_two_mul U p₀ hUT hp₀T hp₀U)
      · exact Or.inr ⟨S, hSU.trans (Finset.subset_insert p₀ U), hSD1, hSD2⟩
  rcases hind T Subset.rfl with hNT_le | ⟨S, hST, hSD1, hSD2⟩
  · rw [hNT_eq] at hNT_le
    omega
  · exact ⟨ε₀, N₁ * ∏ q ∈ S, q, hε₀_pos, hε₀_lt_one, hD_lt_ε₀, hNS_zeroBen S hST, hSD1, hSD2⟩

/-! ### 3. Continued-Fraction-Free Dirichlet Mesh & Generalized Nicolas Théorème 1 -/

/-- **Continued-Fraction-Free Dirichlet Benefit Mesh Lemma (Covering `[0, 2 * log 2]`):**
Given `|v * θ - u| ≥ c₁ / v ^ 6` for `θ = log(3/2) / log 2`, for every `H : ℕ` with
`(3 / c₁) * 128 ≤ H`, there exist natural integers `1 ≤ v`, `u ≤ v`, `M₂`, and `η > 0` such that
`η = |v * θ - u| ≤ 2 * ((c₁ / 3) * H) ^ (-1 / 7)`, `M₂ * v ≤ H`, and `2 < M₂ * η`. -/
theorem cf_free_dirichlet_benefit_mesh {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hirr : ∀ (v : ℕ) (u : ℤ), 1 ≤ v →
      c₁ / (v : ℝ) ^ (6 : ℝ) ≤ |(v : ℝ) * (Real.log (3 / 2) / Real.log 2) - (u : ℝ)|)
    {H : ℕ} (hH : (3 / c₁) * 128 ≤ (H : ℝ)) :
    let θ := Real.log (3 / 2) / Real.log 2
    ∃ (v u M₂ : ℕ) (η : ℝ),
      1 ≤ v ∧ u ≤ v ∧ 0 < η ∧
      η = |(v : ℝ) * θ - (u : ℝ)| ∧
      η ≤ 2 * ((c₁ / 3) * (H : ℝ)) ^ (-(1 / 7 : ℝ)) ∧
      (∀ m ≤ M₂, m * v ≤ H ∧ m * u ≤ H) ∧
      2 < (M₂ : ℝ) * η := by
  intro θ
  obtain ⟨hθ_gt, hθ_lt⟩ := log_three_halves_div_log_two_bounds
  change 1 / 2 < θ at hθ_gt
  change θ < 1 at hθ_lt
  have h128_le : (128 : ℝ) ≤ (c₁ / 3) * (H : ℝ) := by
    have hmul : (c₁ / 3) * ((3 / c₁) * 128) ≤ (c₁ / 3) * (H : ℝ) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    have hsimp : (c₁ / 3) * ((3 / c₁) * 128) = 128 := by
      field_simp [hc₁.ne']
    linarith
  set R : ℝ := ((c₁ / 3) * (H : ℝ)) ^ ((1 : ℝ) / 7)
  have hR_ge2 : 2 ≤ R := by
    have h128_eq : (2 : ℝ) = (128 : ℝ) ^ ((1 : ℝ) / 7) := by
      have : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      norm_num
    rw [h128_eq]
    exact Real.rpow_le_rpow (by norm_num) h128_le (by norm_num)
  let Q : ℕ := ⌊R⌋₊
  have hQ_ge2 : 2 ≤ Q := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hR_ge2)
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  obtain ⟨v, u, hv1, hvQ, happrox⟩ := dirichlet_approx_nat (by linarith : 0 ≤ θ) hQ1
  set η : ℝ := |(v : ℝ) * θ - (u : ℝ)|
  have hη_lt_invQ : η < 1 / (Q : ℝ) := happrox
  have hη_lt_half : η < 1 / 2 := by
    have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge2
    exact hη_lt_invQ.trans_le (one_div_le_one_div_of_le two_pos hQ2)
  have hu_le_v : u ≤ v := by
    have hhigh := (abs_lt.mp hη_lt_half).1
    have hvθ_lt : (v : ℝ) * θ < (v : ℝ) := by
      have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv1
      nlinarith
    have hu_lt : (u : ℝ) < ((v + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have : u < v + 1 := Nat.cast_lt.mp hu_lt
    omega
  have hirr_vu := hirr v (u : ℤ) hv1
  simp only [Int.cast_natCast] at hirr_vu
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv1
  have hη_pos : 0 < η := (div_pos hc₁ (Real.rpow_pos_of_pos hv_pos 6)).trans_le hirr_vu
  have hη_bound : η ≤ 2 * ((c₁ / 3) * (H : ℝ)) ^ (-(1 / 7 : ℝ)) := by
    have hR_lt : R < (Q : ℝ) + 1 := Nat.lt_floor_add_one R
    have hQ1_le : (Q : ℝ) + 1 ≤ 2 * (Q : ℝ) := by
      have : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ1
      linarith
    have hR_le_2Q : R ≤ 2 * (Q : ℝ) := hR_lt.le.trans hQ1_le
    have hR_pos : 0 < R := by linarith
    have hinvQ_le : 1 / (Q : ℝ) ≤ 2 / R := by
      rw [div_le_div_iff₀ hQ_pos hR_pos]
      linarith
    have h2R_eq : 2 / R = 2 * ((c₁ / 3) * (H : ℝ)) ^ (-(1 / 7 : ℝ)) := by
      dsimp [R]
      rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
    exact hη_lt_invQ.le.trans (hinvQ_le.trans_eq h2R_eq)
  let M₂ : ℕ := ⌊2 / η⌋₊ + 1
  have hM₂_gt : 2 < (M₂ : ℝ) * η := by
    have h1 : 2 / η < (M₂ : ℝ) := by
      simpa [M₂] using Nat.lt_floor_add_one (2 / η)
    exact (div_lt_iff₀ hη_pos).mp h1
  have hM₂_le : (M₂ : ℝ) ≤ 3 / η := by
    have hfl : (⌊2 / η⌋₊ : ℝ) ≤ 2 / η := Nat.floor_le (by positivity)
    have h1_le : 1 ≤ 1 / η := by
      rw [one_le_div hη_pos]
      linarith
    have heq : (M₂ : ℝ) = (⌊2 / η⌋₊ : ℝ) + 1 := by dsimp [M₂]; push_cast; rfl
    calc (M₂ : ℝ) ≤ 2 / η + 1 := by linarith
      _ ≤ 2 / η + 1 / η := by linarith
      _ = 3 / η := by ring
  have hM₂v_le_H : M₂ * v ≤ H := by
    have hv6_eq : (v : ℝ) ^ (6 : ℝ) = (v : ℝ) ^ (6 : ℕ) := Real.rpow_natCast (v : ℝ) 6
    rw [hv6_eq] at hirr_vu
    have hinvη : 1 / η ≤ (v : ℝ) ^ (6 : ℕ) / c₁ := by
      rw [div_le_div_iff₀ hη_pos hc₁]
      have := (div_le_iff₀ (pow_pos hv_pos 6)).mp hirr_vu
      nlinarith
    have hQ_le_R : (Q : ℝ) ≤ R := Nat.floor_le (by positivity)
    have hQ7_le : (Q : ℝ) ^ (7 : ℕ) ≤ (c₁ / 3) * (H : ℝ) := by
      calc (Q : ℝ) ^ (7 : ℕ) ≤ R ^ (7 : ℕ) := pow_le_pow_left₀ (by positivity) hQ_le_R 7
        _ = (c₁ / 3) * (H : ℝ) := by
            dsimp [R]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have hv_le_Q : (v : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hvQ
    have hv7_le : (v : ℝ) ^ (7 : ℕ) ≤ (Q : ℝ) ^ (7 : ℕ) :=
      pow_le_pow_left₀ hv_pos.le hv_le_Q 7
    have hcast_le : ((M₂ * v : ℕ) : ℝ) ≤ (H : ℝ) := by
      push_cast
      calc (M₂ : ℝ) * (v : ℝ)
          ≤ (3 / η) * (v : ℝ) := mul_le_mul_of_nonneg_right hM₂_le hv_pos.le
        _ = 3 * (v : ℝ) * (1 / η) := by ring
        _ ≤ 3 * (v : ℝ) * ((v : ℝ) ^ (6 : ℕ) / c₁) :=
            mul_le_mul_of_nonneg_left hinvη (by positivity)
        _ = (3 / c₁) * (v : ℝ) ^ (7 : ℕ) := by ring
        _ ≤ (3 / c₁) * ((c₁ / 3) * (H : ℝ)) :=
            mul_le_mul_of_nonneg_left (hv7_le.trans hQ7_le) (by positivity)
        _ = (H : ℝ) := by
            field_simp [hc₁.ne']
    exact Nat.cast_le.mp hcast_le
  refine ⟨v, u, M₂, η, hv1, hu_le_v, hη_pos, rfl, hη_bound, ?_, hM₂_gt⟩
  intro m hm
  have hmv : m * v ≤ H := (Nat.mul_le_mul_right v hm).trans hM₂v_le_H
  have hmu : m * u ≤ H := (Nat.mul_le_mul_left m hu_le_v).trans hmv
  exact ⟨hmv, hmu⟩

private theorem benefit_perturbation_of_zeroBenefit {ε : ℝ} (hε : 0 < ε) {N_star : ℕ}
    (hN : 1 ≤ N_star) (hben0 : benefit ε N_star = 0)
    {U V : Finset ℕ} (hU_prime : ∀ p ∈ U, p.Prime) (hV_prime : ∀ r ∈ V, r.Prime)
    (hV_dvd : ∀ r ∈ V, r ∣ N_star) :
    let M := (N_star / ∏ r ∈ V, r) * ∏ p ∈ U, p
    1 ≤ M ∧
      benefit ε M =
        ε * ((∑ p ∈ U, Real.log (p : ℝ)) - (∑ r ∈ V, Real.log (r : ℝ))) -
          (Real.log (σ 0 M : ℝ) - Real.log (σ 0 N_star : ℝ)) := by
  intro M
  have hPV_dvd : (∏ r ∈ V, r) ∣ N_star := prod_primes_dvd_of_forall_dvd hV_prime hV_dvd
  have hPV_pos : 0 < ∏ r ∈ V, r := Finset.prod_pos fun r hr => (hV_prime r hr).pos
  have hPU_pos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp => (hU_prime p hp).pos
  have hdiv_pos : 0 < N_star / ∏ r ∈ V, r := Nat.div_pos (Nat.le_of_dvd hN hPV_dvd) hPV_pos
  have hM1 : 1 ≤ M := Nat.mul_pos hdiv_pos hPU_pos
  refine ⟨hM1, ?_⟩
  have hmul_nat : M * ∏ r ∈ V, r = N_star * ∏ p ∈ U, p := by
    calc ((N_star / ∏ r ∈ V, r) * ∏ p ∈ U, p) * ∏ r ∈ V, r
        = ((N_star / ∏ r ∈ V, r) * ∏ r ∈ V, r) * ∏ p ∈ U, p := by ring
      _ = N_star * ∏ p ∈ U, p := by rw [Nat.div_mul_cancel hPV_dvd]
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hN_rpos : (0 : ℝ) < (N_star : ℝ) := Nat.cast_pos.mpr hN
  have hPV_rpos : (0 : ℝ) < ((∏ r ∈ V, r : ℕ) : ℝ) := Nat.cast_pos.mpr hPV_pos
  have hPU_rpos : (0 : ℝ) < ((∏ p ∈ U, p : ℕ) : ℝ) := Nat.cast_pos.mpr hPU_pos
  have hlog_eq :
      Real.log (M : ℝ) + ∑ r ∈ V, Real.log (r : ℝ) =
        Real.log (N_star : ℝ) + ∑ p ∈ U, Real.log (p : ℝ) := by
    have hmul_real :
        (M : ℝ) * ((∏ r ∈ V, r : ℕ) : ℝ) = (N_star : ℝ) * ((∏ p ∈ U, p : ℕ) : ℝ) := by
      have hcast : ((M * ∏ r ∈ V, r : ℕ) : ℝ) = ((N_star * ∏ p ∈ U, p : ℕ) : ℝ) :=
        congrArg Nat.cast hmul_nat
      rwa [Nat.cast_mul M _, Nat.cast_mul N_star _] at hcast
    have hlog := congrArg Real.log hmul_real
    rw [Real.log_mul hM_rpos.ne' hPV_rpos.ne',
      Real.log_mul hN_rpos.ne' hPU_rpos.ne',
      Nat.cast_prod, Nat.cast_prod,
      Real.log_prod (fun r hr => Nat.cast_ne_zero.mpr (hV_prime r hr).ne_zero),
      Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hU_prime p hp).ne_zero)] at hlog
    exact hlog
  have hbenM := benefit_eq_log_objective_sub hε hM1
  have hbenN := benefit_eq_log_objective_sub hε hN
  rw [hben0] at hbenN
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Generalized Nicolas (1971) Théorème 1 on a Factor-of-4 Divisor Band `[σ 0 N*, 4 * σ 0 N*]`:**
Assuming `ShortIntervalPrimeHypothesis`, there exist absolute constants `γ > 0`, `C₁ > 0`, and
`X₁ ≥ 6000000` such that for every `0 < ε` with `X₁ ≤ (2 : ℝ) ^ (1 / ε)`, every zero-benefit
tie-variant `N_star` (`IsZeroBenefit ε N_star`), and every highly composite `A` satisfying
`σ 0 N_star ≤ σ 0 A ≤ 4 * σ 0 N_star`,
`benefit ε A ≤ C₁ * ((2 : ℝ) ^ (1 / ε)) ^ (-γ)`. -/
theorem zeroBenefit_band_benefit_bound (h_short : ShortIntervalPrimeHypothesis) :
    ∃ (γ C₁ X₁ : ℝ),
      0 < γ ∧ 0 < C₁ ∧ 6000000 ≤ X₁ ∧
      ∀ {ε : ℝ}, 0 < ε →
        X₁ ≤ (2 : ℝ) ^ (1 / ε) →
        ∀ {N_star A : ℕ},
          IsZeroBenefit ε N_star →
          IsHighlyComposite A →
          σ 0 N_star ≤ σ 0 A →
          σ 0 A ≤ 4 * σ 0 N_star →
          benefit ε A ≤ C₁ * ((2 : ℝ) ^ (1 / ε)) ^ (-γ) := by
  obtain ⟨τ₀, hτ₀_pos, hτ₀_lt, hshort_ev⟩ := h_short
  obtain ⟨Y₀', hY₀'⟩ := eventually_atTop.mp hshort_ev
  let Y₀ : ℝ := max Y₀' 2
  have hshort : ∀ y : ℝ, Y₀ ≤ y → ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y + y ^ τ₀ :=
    fun y hy => hY₀' y ((le_max_left _ _).trans hy)
  obtain ⟨c₁, hc₁_pos, hirr⟩ := irrationality_measure_log2_three_halves
  let θ : ℝ := Real.log (3 / 2) / Real.log 2
  obtain ⟨hθ_gt, hθ_lt⟩ := log_three_halves_div_log_two_bounds
  change 1 / 2 < θ at hθ_gt
  change θ < 1 at hθ_lt
  have hθ_pos : 0 < θ := by linarith
  let γ : ℝ := θ * (1 - τ₀) / 15
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    have : 0 < 1 - τ₀ := by linarith
    positivity
  let C₁ : ℝ := 8 + 2 * Real.log 2 * (c₁ / 6) ^ (-(1 / 7 : ℝ))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC₁_pos : 0 < C₁ := by
    dsimp [C₁]
    have : 0 < (c₁ / 6) ^ (-(1 / 7 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  let X₁ : ℝ :=
    max 6000000
      (max (((3 / c₁) * 128 + 2) ^ (1 / (7 * γ)))
        (max ((2 * Y₀ + 20) ^ (1 / θ))
          ((16 : ℝ) ^ (1 / (8 * γ)))))
  refine ⟨γ, C₁, X₁, hγ_pos, hC₁_pos, le_max_left _ _, ?_⟩
  intro ε hε hx_ge N_star A hN_zero hA hσ_low hσ_high
  set x : ℝ := (2 : ℝ) ^ (1 / ε)
  set x_2 : ℝ := layerScale ε 2
  set x_3 : ℝ := layerScale ε 3
  have hx_6M : 6000000 ≤ x := (le_max_left _ _).trans hx_ge
  have hx_pos : 0 < x := by linarith
  have hx2_eq_rpow : x_2 = x ^ θ := by
    rw [show x_2 = layerScale ε 2 from rfl, layerScale_eq_x_rpow hε (k := 2) (by decide)]
    congr 2
    norm_num
  have hε_le_fifth : ε ≤ 1 / 5 := by
    by_contra! hgt
    have hinv : 1 / ε < 5 := by
      rw [div_lt_iff₀ hε]
      linarith
    have hx_lt : x < 32 := by
      calc x = (2 : ℝ) ^ (1 / ε) := rfl
        _ < (2 : ℝ) ^ (5 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hinv
        _ = 32 := by norm_num
    linarith
  have hinv_ge5 : (5 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have h4x2_lt_x : 4 * x_2 < x := by
    have hquot : x / x_2 = (4 / 3 : ℝ) ^ (1 / ε) := by
      dsimp [x, x_2, layerScale]
      rw [show ((2 : ℝ) + 1) / (2 : ℝ) = 3 / 2 by norm_num,
        ← Real.div_rpow two_pos.le (by norm_num)]
      norm_num
    have h43_5 : (4 : ℝ) < (4 / 3 : ℝ) ^ (1 / ε) := by
      calc (4 : ℝ) < (4 / 3 : ℝ) ^ (5 : ℝ) := by norm_num
        _ ≤ (4 / 3 : ℝ) ^ (1 / ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv_ge5
    have hx2_pos : 0 < x_2 := layerScale_pos (by omega)
    have := (lt_div_iff₀ hx2_pos).mp (h43_5.trans_eq hquot.symm)
    linarith
  have hx3_lt_x2 : x_3 < (4 / 7 : ℝ) * x_2 := by
    have hquot : x_2 / x_3 = (9 / 8 : ℝ) ^ (1 / ε) := by
      dsimp [x_2, x_3, layerScale]
      rw [show ((2 : ℝ) + 1) / (2 : ℝ) = 3 / 2 by norm_num,
        show ((3 : ℝ) + 1) / (3 : ℝ) = 4 / 3 by norm_num,
        ← Real.div_rpow (by norm_num) (by norm_num)]
      norm_num
    have h98_5 : (7 / 4 : ℝ) < (9 / 8 : ℝ) ^ (1 / ε) := by
      calc (7 / 4 : ℝ) < (9 / 8 : ℝ) ^ (5 : ℝ) := by norm_num
        _ ≤ (9 / 8 : ℝ) ^ (1 / ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv_ge5
    have hx3_pos : 0 < x_3 := layerScale_pos (by omega)
    have := (lt_div_iff₀ hx3_pos).mp (h98_5.trans_eq hquot.symm)
    linarith
  have hx2_ge_Y : 2 * Y₀ + 20 ≤ x_2 := by
    have h1 : (2 * Y₀ + 20) ^ (1 / θ) ≤ x :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx_ge
    calc 2 * Y₀ + 20
        = ((2 * Y₀ + 20) ^ (1 / θ)) ^ θ := by
          rw [← Real.rpow_mul (by dsimp [Y₀]; positivity),
            one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
      _ ≤ x ^ θ := Real.rpow_le_rpow (by dsimp [Y₀]; positivity) h1 hθ_pos.le
      _ = x_2 := hx2_eq_rpow.symm
  have hY₀_ge2 : (2 : ℝ) ≤ Y₀ := le_max_right _ _
  have hx2_ge20 : (20 : ℝ) ≤ x_2 := by linarith
  -- Choose `H = ⌊x ^ (7 * γ)⌋₊`
  let H : ℕ := ⌊x ^ (7 * γ)⌋₊
  have hx7γ_ge : (3 / c₁) * 128 + 2 ≤ x ^ (7 * γ) := by
    have h1 : ((3 / c₁) * 128 + 2) ^ (1 / (7 * γ)) ≤ x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hx_ge
    calc (3 / c₁) * 128 + 2
        = (((3 / c₁) * 128 + 2) ^ (1 / (7 * γ))) ^ (7 * γ) := by
          rw [← Real.rpow_mul (by positivity),
            one_div_mul_cancel (by positivity), Real.rpow_one]
      _ ≤ x ^ (7 * γ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hH_ge_128 : (3 / c₁) * 128 ≤ (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ (7 * γ))
    change x ^ (7 * γ) < (H : ℝ) + 1 at hlt
    linarith
  have hH_ge1 : 1 ≤ H := by
    have : (1 : ℝ) < (H : ℝ) := by
      have hlt := Nat.lt_floor_add_one (x ^ (7 * γ))
      change x ^ (7 * γ) < (H : ℝ) + 1 at hlt
      have : (0 : ℝ) < (3 / c₁) * 128 := by positivity
      linarith
    exact_mod_cast this.le
  have hH_le_x7γ : (H : ℝ) ≤ x ^ (7 * γ) := Nat.floor_le (by positivity)
  have hx7γ_le_2H : x ^ (7 * γ) ≤ 2 * (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ (7 * γ))
    change x ^ (7 * γ) < (H : ℝ) + 1 at hlt
    have h1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH_ge1
    linarith
  have hx8γ_ge16 : (16 : ℝ) ≤ x ^ (8 * γ) := by
    have h1 : (16 : ℝ) ^ (1 / (8 * γ)) ≤ x :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx_ge
    calc (16 : ℝ)
        = ((16 : ℝ) ^ (1 / (8 * γ))) ^ (8 * γ) := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity), Real.rpow_one]
      _ ≤ x ^ (8 * γ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h2H_x2τ : 2 * (H : ℝ) * x_2 ^ τ₀ ≤ (1 / 8 : ℝ) * x_2 := by
    have hexp_eq : 7 * γ + θ * τ₀ = θ - 8 * γ := by
      dsimp [γ]; ring
    have hprod : (H : ℝ) * x_2 ^ τ₀ ≤ x ^ (θ - 8 * γ) := by
      calc (H : ℝ) * x_2 ^ τ₀
          ≤ x ^ (7 * γ) * (x ^ θ) ^ τ₀ := by
            rw [← hx2_eq_rpow]
            exact mul_le_mul_of_nonneg_right hH_le_x7γ (by positivity)
        _ = x ^ (7 * γ) * x ^ (θ * τ₀) := by rw [← Real.rpow_mul hx_pos.le]
        _ = x ^ (7 * γ + θ * τ₀) := (Real.rpow_add hx_pos _ _).symm
        _ = x ^ (θ - 8 * γ) := by rw [hexp_eq]
    have hsplit : x_2 = x ^ (8 * γ) * x ^ (θ - 8 * γ) := by
      rw [hx2_eq_rpow, ← Real.rpow_add hx_pos]
      congr 1; ring
    have hpos_r : 0 < x ^ (θ - 8 * γ) := Real.rpow_pos_of_pos hx_pos _
    calc 2 * (H : ℝ) * x_2 ^ τ₀
        = 2 * ((H : ℝ) * x_2 ^ τ₀) := by ring
      _ ≤ 2 * x ^ (θ - 8 * γ) := mul_le_mul_of_nonneg_left hprod zero_le_two
      _ = (1 / 8 : ℝ) * (16 * x ^ (θ - 8 * γ)) := by ring
      _ ≤ (1 / 8 : ℝ) * (x ^ (8 * γ) * x ^ (θ - 8 * γ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx8γ_ge16 hpos_r.le) (by norm_num)
      _ = (1 / 8 : ℝ) * x_2 := by rw [← hsplit]
  have h2H_xτ : 2 * (H : ℝ) * x ^ τ₀ ≤ (1 / 8 : ℝ) * x := by
    have hexp_le : 7 * γ + τ₀ ≤ 1 - 8 * γ := by
      have : θ * (1 - τ₀) < 1 * (1 - τ₀) :=
        mul_lt_mul_of_pos_right hθ_lt (by linarith)
      dsimp [γ]
      linarith
    have hprod : (H : ℝ) * x ^ τ₀ ≤ x ^ (1 - 8 * γ) := by
      calc (H : ℝ) * x ^ τ₀
          ≤ x ^ (7 * γ) * x ^ τ₀ := mul_le_mul_of_nonneg_right hH_le_x7γ (by positivity)
        _ = x ^ (7 * γ + τ₀) := (Real.rpow_add hx_pos _ _).symm
        _ ≤ x ^ (1 - 8 * γ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
    have hsplit : x = x ^ (8 * γ) * x ^ (1 - 8 * γ) := by
      conv_lhs => rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]
      congr 1; ring
    have hpos_r : 0 < x ^ (1 - 8 * γ) := Real.rpow_pos_of_pos hx_pos _
    calc 2 * (H : ℝ) * x ^ τ₀
        = 2 * ((H : ℝ) * x ^ τ₀) := by ring
      _ ≤ 2 * x ^ (1 - 8 * γ) := mul_le_mul_of_nonneg_left hprod zero_le_two
      _ = (1 / 8 : ℝ) * (16 * x ^ (1 - 8 * γ)) := by ring
      _ ≤ (1 / 8 : ℝ) * (x ^ (8 * γ) * x ^ (1 - 8 * γ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx8γ_ge16 hpos_r.le) (by norm_num)
      _ = (1 / 8 : ℝ) * x := by rw [← hsplit]
  -- Invoke the continued-fraction-free Dirichlet mesh
  obtain ⟨v, u, M₂, η, _, _, hη_pos, hη_eq, hη_bound, hm_le_H, hM₂η_gt2⟩ :=
    cf_free_dirichlet_benefit_mesh hc₁_pos hirr hH_ge_128
  have hη_step_bound :
      η * Real.log 2 ≤
        (2 * Real.log 2 * (c₁ / 6) ^ (-(1 / 7 : ℝ))) * x ^ (-γ) := by
    have hc6_le : (c₁ / 6) * x ^ (7 * γ) ≤ (c₁ / 3) * (H : ℝ) := by
      have := mul_le_mul_of_nonneg_left hx7γ_le_2H (show 0 ≤ c₁ / 6 by positivity)
      linarith
    have hrpow_anti :
        ((c₁ / 3) * (H : ℝ)) ^ (-(1 / 7 : ℝ)) ≤
          ((c₁ / 6) * x ^ (7 * γ)) ^ (-(1 / 7 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hc6_le (by norm_num))
    have hfactor :
        ((c₁ / 6) * x ^ (7 * γ)) ^ (-(1 / 7 : ℝ)) =
          (c₁ / 6) ^ (-(1 / 7 : ℝ)) * x ^ (-γ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx_pos.le]
      congr 2
      ring
    calc η * Real.log 2
        ≤ (2 * ((c₁ / 3) * (H : ℝ)) ^ (-(1 / 7 : ℝ))) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hη_bound hlog2_pos.le
      _ ≤ (2 * (((c₁ / 6) * x ^ (7 * γ)) ^ (-(1 / 7 : ℝ)))) * Real.log 2 := by gcongr
      _ = (2 * Real.log 2 * (c₁ / 6) ^ (-(1 / 7 : ℝ))) * x ^ (-γ) := by
          rw [hfactor]; ring
  have hH2_bound : (H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)) ≤ x ^ (-γ) := by
    calc (H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀))
        ≤ (x ^ (7 * γ)) ^ (2 : ℕ) * (x ^ θ) ^ (-(1 - τ₀)) := by
          rw [← hx2_eq_rpow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hH_le_x7γ 2)
            (by positivity)
      _ = x ^ (14 * γ) * x ^ (-(θ * (1 - τ₀))) := by
          rw [← Real.rpow_natCast (x ^ (7 * γ)) 2, ← Real.rpow_mul hx_pos.le,
            ← Real.rpow_mul hx_pos.le]
          congr 2 <;> ring
      _ = x ^ (14 * γ + -(θ * (1 - τ₀))) := (Real.rpow_add hx_pos _ _).symm
      _ = x ^ (-γ) := by
          congr 1; dsimp [γ]; ring
  -- Construct for every `m ≤ M₂` a witness `M_m` with `log(σ 0 M_m / σ 0 N*) = m * η * log 2`
  -- and `benefit ε M_m ≤ 8 * x ^ (-γ)`
  have hlogx : ε * Real.log x = Real.log 2 := by
    dsimp [x]; rw [Real.log_rpow two_pos]; field_simp [hε.ne']
  have hlogx2 : ε * Real.log x_2 = Real.log (3 / 2) := by
    have h := mul_log_layerScale hε (k := 2) (by omega)
    norm_num at h
    exact h
  have hlog32_eq : Real.log (3 / 2) = θ * Real.log 2 := by
    dsimp [θ]; exact (div_mul_cancel₀ _ hlog2_pos.ne').symm
  have hσN_pos : (0 : ℝ) < (σ 0 N_star : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hN_zero.1)
  have hN_ne0 : N_star ≠ 0 := Nat.pos_iff_ne_zero.mp hN_zero.1
  have hx2m1_τ_nn : 0 ≤ (x_2 - 1) ^ τ₀ := Real.rpow_nonneg (by linarith) τ₀
  have hxm1_τ_nn : 0 ≤ (x - 1) ^ τ₀ := Real.rpow_nonneg (by linarith) τ₀
  have hexists_mesh_point :
      ∀ m ≤ M₂, ∃ M_m : ℕ,
        1 ≤ M_m ∧
        Real.log ((σ 0 M_m : ℝ) / (σ 0 N_star : ℝ)) = (m : ℝ) * η * Real.log 2 ∧
        benefit ε M_m ≤ 8 * x ^ (-γ) := by
    intro m hm
    obtain ⟨hmv, hmu⟩ := hm_le_H m hm
    set h := m * v
    set k := m * u
    have hh_le : (h : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hmv
    have hk_le : (k : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hmu
    have hvu_ne : (v : ℝ) * θ ≠ (u : ℝ) := by
      intro heq
      rw [heq, sub_self, abs_zero] at hη_eq
      linarith
    rcases lt_or_gt_of_ne hvu_ne with hlt_vu | hgt_vu
    · -- Case 2 (`v * θ < u`, so `η = u - v * θ`): divide by `h` primes below `x_2 - 1`,
      -- multiply by `k` primes above `x`
      have hη_val : η = (u : ℝ) - (v : ℝ) * θ := by
        rw [hη_eq, abs_of_neg (by linarith)]
        ring
      have hshort_down : 2 * (h : ℝ) * (x_2 - 1) ^ τ₀ ≤ (x_2 - 1) / 2 := by
        have hr : (x_2 - 1) ^ τ₀ ≤ x_2 ^ τ₀ :=
          Real.rpow_le_rpow (by linarith) (by linarith) hτ₀_pos.le
        have h1 : 2 * (h : ℝ) * (x_2 - 1) ^ τ₀ ≤ 2 * (H : ℝ) * x_2 ^ τ₀ := by
          calc 2 * (h : ℝ) * (x_2 - 1) ^ τ₀
              ≤ 2 * (H : ℝ) * (x_2 - 1) ^ τ₀ := by gcongr
            _ ≤ 2 * (H : ℝ) * x_2 ^ τ₀ := by gcongr
        linarith
      obtain ⟨S_down, hSd_card, hSd⟩ :=
        exists_finset_primes_below_of_shortInterval hτ₀_pos hshort
          (y := x_2 - 1) (by linarith) (by linarith) h hshort_down
      have hshort_up : 2 * (k : ℝ) * x ^ τ₀ ≤ x / 2 := by
        have h1 : 2 * (k : ℝ) * x ^ τ₀ ≤ 2 * (H : ℝ) * x ^ τ₀ := by gcongr
        linarith
      obtain ⟨S_up_x, hSu_card, hSu⟩ :=
        exists_finset_primes_above_of_shortInterval hτ₀_pos hτ₀_lt hshort
          (y := x) hx_pos.le (by dsimp [Y₀] at hx2_ge_Y; linarith) k hshort_up
      have hSd_prime : ∀ q ∈ S_down, q.Prime := fun q hq => (hSd q hq).1
      have hSu_prime : ∀ P ∈ S_up_x, P.Prime := fun P hP => (hSu P hP).1
      have hSd_fac2 : ∀ q ∈ S_down, N_star.factorization q = 2 := by
        intro q hq
        obtain ⟨hq_p, hq_gt, hq_le⟩ := hSd q hq
        have hr : (x_2 - 1) ^ τ₀ ≤ x_2 ^ τ₀ :=
          Real.rpow_le_rpow (by linarith) (by linarith) hτ₀_pos.le
        have h2h : 2 * (h : ℝ) * (x_2 - 1) ^ τ₀ ≤ (1 / 8 : ℝ) * x_2 := by
          calc 2 * (h : ℝ) * (x_2 - 1) ^ τ₀
              ≤ 2 * (H : ℝ) * x_2 ^ τ₀ := by
                calc 2 * (h : ℝ) * (x_2 - 1) ^ τ₀ ≤ 2 * (H : ℝ) * (x_2 - 1) ^ τ₀ := by gcongr
                  _ ≤ 2 * (H : ℝ) * x_2 ^ τ₀ := by gcongr
            _ ≤ (1 / 8 : ℝ) * x_2 := h2H_x2τ
        exact hN_zero.factorization_eq_two_of_between hε hq_p (by linarith) (by linarith)
      have hSd_dvd : ∀ q ∈ S_down, q ∣ N_star := fun q hq =>
        ((hSd_prime q hq).dvd_iff_one_le_factorization hN_ne0).mpr (by rw [hSd_fac2 q hq]; omega)
      have hSu_ndvd : ∀ P ∈ S_up_x, ¬ P ∣ N_star := fun P hP =>
        hN_zero.not_dvd_of_gt_x hε (hSu_prime P hP) (hSu P hP).2.1
      set M_m := (N_star / ∏ q ∈ S_down, q) * ∏ P ∈ S_up_x, P
      obtain ⟨hMm_one, hMm_ben_eq⟩ :=
        benefit_perturbation_of_zeroBenefit hε hN_zero.1 hN_zero.2.1
          hSu_prime hSd_prime hSd_dvd
      have hPSd_dvd : (∏ q ∈ S_down, q) ∣ N_star :=
        prod_primes_dvd_of_forall_dvd hSd_prime hSd_dvd
      have hdiv_pos : 0 < N_star / ∏ q ∈ S_down, q :=
        Nat.div_pos (Nat.le_of_dvd hN_zero.1 hPSd_dvd)
          (Finset.prod_pos fun q hq => (hSd_prime q hq).pos)
      have hSu_ndvd_div : ∀ P ∈ S_up_x, ¬ P ∣ (N_star / ∏ q ∈ S_down, q) := by
        intro P hP hdvd_div
        exact hSu_ndvd P hP
          (dvd_of_mul_right_dvd ((Nat.div_mul_cancel hPSd_dvd) ▸ mul_dvd_mul_right hdvd_div _))
      have hσ_mul : σ 0 M_m = 2 ^ k * σ 0 (N_star / ∏ q ∈ S_down, q) := by
        have := sigma_zero_mul_prod_primes_of_forall_not_dvd hdiv_pos.ne' hSu_prime hSu_ndvd_div
        rwa [hSu_card] at this
      have hσ_div : 3 ^ h * σ 0 (N_star / ∏ q ∈ S_down, q) = 2 ^ h * σ 0 N_star := by
        have hdiv_id := prod_mul_sigma_zero_div_prod_primes hN_ne0 hSd_prime hSd_dvd
        have h3 : ∏ q ∈ S_down, (N_star.factorization q + 1) = 3 ^ h := by
          calc ∏ q ∈ S_down, (N_star.factorization q + 1)
              = ∏ _q ∈ S_down, 3 := Finset.prod_congr rfl fun q hq => by rw [hSd_fac2 q hq]
            _ = 3 ^ h := by rw [Finset.prod_const, hSd_card]
        have h2 : ∏ q ∈ S_down, N_star.factorization q = 2 ^ h := by
          calc ∏ q ∈ S_down, N_star.factorization q
              = ∏ _q ∈ S_down, 2 := Finset.prod_congr rfl fun q hq => hSd_fac2 q hq
            _ = 2 ^ h := by rw [Finset.prod_const, hSd_card]
        rwa [h3, h2] at hdiv_id
      have hσ_rel : 3 ^ h * σ 0 M_m = 2 ^ h * 2 ^ k * σ 0 N_star := by
        calc 3 ^ h * σ 0 M_m
            = 2 ^ k * (3 ^ h * σ 0 (N_star / ∏ q ∈ S_down, q)) := by rw [hσ_mul]; ring
          _ = 2 ^ h * 2 ^ k * σ 0 N_star := by rw [hσ_div]; ring
      have hlog_σ_diff :
          Real.log ((σ 0 M_m : ℝ) / (σ 0 N_star : ℝ)) = (m : ℝ) * η * Real.log 2 := by
        have hσM_pos : (0 : ℝ) < (σ 0 M_m : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hMm_one)
        have hcast : ((3 ^ h * σ 0 M_m : ℕ) : ℝ) = ((2 ^ h * 2 ^ k * σ 0 N_star : ℕ) : ℝ) :=
          congrArg Nat.cast hσ_rel
        have hlog := congrArg Real.log hcast
        push_cast at hlog
        rw [Real.log_mul (by positivity) hσM_pos.ne',
          Real.log_mul (by positivity) hσN_pos.ne',
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow] at hlog
        have hlog32_sub : Real.log 3 - Real.log 2 = Real.log (3 / 2) :=
          (Real.log_div (by norm_num) (by norm_num)).symm
        have hhk : (h : ℝ) = (m : ℝ) * (v : ℝ) ∧ (k : ℝ) = (m : ℝ) * (u : ℝ) := by
          dsimp [h, k]; constructor <;> push_cast <;> ring
        have hsub :
            Real.log (σ 0 M_m : ℝ) - Real.log (σ 0 N_star : ℝ) =
              (k : ℝ) * Real.log 2 - (h : ℝ) * (Real.log 3 - Real.log 2) := by
          linarith only [hlog]
        rw [Real.log_div hσM_pos.ne' hσN_pos.ne', hsub, hlog32_sub, hlog32_eq,
          hhk.1, hhk.2, hη_val]
        ring
      -- Bound `benefit ε M_m ≤ 8 * x ^ (-γ)`
      have hsum_up_le :
          ∑ P ∈ S_up_x, (Real.log (P : ℝ) - Real.log x) ≤
            2 * (H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)) := by
        have hpt : ∀ P ∈ S_up_x,
            Real.log (P : ℝ) - Real.log x ≤ 2 * (H : ℝ) * x_2 ^ (-(1 - τ₀)) := by
          intro P hP
          obtain ⟨_, hP_gt, hP_le⟩ := hSu P hP
          have h1 : Real.log ((P : ℝ) / x) ≤ (P : ℝ) / x - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (by linarith) hx_pos)
          rw [Real.log_div (by linarith) hx_pos.ne'] at h1
          have h2 : (P : ℝ) / x - 1 ≤ 2 * (H : ℝ) * x ^ (-(1 - τ₀)) := by
            have hkH : 2 * (k : ℝ) * x ^ τ₀ ≤ 2 * (H : ℝ) * x ^ τ₀ := by gcongr
            have hx_eq_τ : x ^ τ₀ / x = x ^ (-(1 - τ₀)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]
              congr 1; ring
            have hdiv : ((P : ℝ) - x) / x ≤ (2 * (H : ℝ) * x ^ τ₀) / x :=
              div_le_div_of_nonneg_right (by linarith) hx_pos.le
            have hrew1 : (P : ℝ) / x - 1 = ((P : ℝ) - x) / x := by field_simp [hx_pos.ne']
            have hrew2 : (2 * (H : ℝ) * x ^ τ₀) / x = 2 * (H : ℝ) * (x ^ τ₀ / x) := by ring
            rw [hrew1]
            exact hdiv.trans_eq (hrew2.trans (by rw [hx_eq_τ]))
          have h3 : x ^ (-(1 - τ₀)) ≤ x_2 ^ (-(1 - τ₀)) := by
            rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (by linarith)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
              (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
          calc Real.log (P : ℝ) - Real.log x
              ≤ 2 * (H : ℝ) * x ^ (-(1 - τ₀)) := h1.trans h2
            _ ≤ 2 * (H : ℝ) * x_2 ^ (-(1 - τ₀)) := by gcongr
        calc ∑ P ∈ S_up_x, (Real.log (P : ℝ) - Real.log x)
            ≤ ∑ _P ∈ S_up_x, (2 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := Finset.sum_le_sum hpt
          _ = (k : ℝ) * (2 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := by
              rw [Finset.sum_const, hSu_card, nsmul_eq_mul]
          _ ≤ (H : ℝ) * (2 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := by gcongr
          _ = 2 * (H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)) := by ring
      have hsum_down_le :
          ∑ q ∈ S_down, (Real.log x_2 - Real.log (q : ℝ)) ≤
            6 * (H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)) := by
        have h1_le_x2τ : (1 : ℝ) ≤ x_2 ^ τ₀ := Real.one_le_rpow (by linarith) hτ₀_pos.le
        have hpt : ∀ q ∈ S_down,
            Real.log x_2 - Real.log (q : ℝ) ≤ 6 * (H : ℝ) * x_2 ^ (-(1 - τ₀)) := by
          intro q hq
          obtain ⟨hq_p, hq_gt, hq_le⟩ := hSd q hq
          have hr : (x_2 - 1) ^ τ₀ ≤ x_2 ^ τ₀ :=
            Real.rpow_le_rpow (by linarith) (by linarith) hτ₀_pos.le
          have h2h : 2 * (h : ℝ) * (x_2 - 1) ^ τ₀ ≤ 2 * (H : ℝ) * x_2 ^ τ₀ := by
            calc 2 * (h : ℝ) * (x_2 - 1) ^ τ₀ ≤ 2 * (H : ℝ) * (x_2 - 1) ^ τ₀ := by gcongr
              _ ≤ 2 * (H : ℝ) * x_2 ^ τ₀ := by gcongr
          have hq_ge_half : x_2 / 2 ≤ (q : ℝ) := by linarith
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_p.pos
          have h1 : Real.log (x_2 / (q : ℝ)) ≤ x_2 / (q : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (by linarith) hq_pos)
          rw [Real.log_div (by linarith) hq_pos.ne'] at h1
          have h2 : x_2 / (q : ℝ) - 1 ≤ 2 * (x_2 - (q : ℝ)) / x_2 := by
            have hrew : x_2 / (q : ℝ) - 1 = (x_2 - (q : ℝ)) / (q : ℝ) := by
              field_simp [hq_pos.ne']
            rw [hrew]
            have hdiv := div_le_div_of_nonneg_left (show 0 ≤ x_2 - (q : ℝ) by linarith)
              (by linarith : 0 < x_2 / 2) hq_ge_half
            have hrew2 : (x_2 - (q : ℝ)) / (x_2 / 2) = 2 * (x_2 - (q : ℝ)) / x_2 := by ring
            exact hdiv.trans_eq hrew2
          have hgap : x_2 - (q : ℝ) ≤ 3 * (H : ℝ) * x_2 ^ τ₀ := by
            have hH1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH_ge1
            have : (1 : ℝ) ≤ (H : ℝ) * x_2 ^ τ₀ := one_le_mul_of_one_le_of_one_le hH1 h1_le_x2τ
            linarith
          have hx2_eq_τ : x_2 ^ τ₀ / x_2 = x_2 ^ (-(1 - τ₀)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one x_2, ← Real.rpow_add (by linarith)]
            congr 1; ring
          calc Real.log x_2 - Real.log (q : ℝ)
              ≤ 2 * (x_2 - (q : ℝ)) / x_2 := h1.trans h2
            _ ≤ 2 * (3 * (H : ℝ) * x_2 ^ τ₀) / x_2 :=
                div_le_div_of_nonneg_right (by linarith) (by linarith)
            _ = 6 * (H : ℝ) * (x_2 ^ τ₀ / x_2) := by ring
            _ = 6 * (H : ℝ) * x_2 ^ (-(1 - τ₀)) := by rw [hx2_eq_τ]
        calc ∑ q ∈ S_down, (Real.log x_2 - Real.log (q : ℝ))
            ≤ ∑ _q ∈ S_down, (6 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := Finset.sum_le_sum hpt
          _ = (h : ℝ) * (6 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := by
              rw [Finset.sum_const, hSd_card, nsmul_eq_mul]
          _ ≤ (H : ℝ) * (6 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := by gcongr
          _ = 6 * (H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)) := by ring
      have hben_decomp :
          benefit ε M_m =
            ε * (∑ P ∈ S_up_x, (Real.log (P : ℝ) - Real.log x)) +
              ε * (∑ q ∈ S_down, (Real.log x_2 - Real.log (q : ℝ))) := by
        have hσM_pos : (0 : ℝ) < (σ 0 M_m : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hMm_one)
        have hdiv_log :
            Real.log (σ 0 M_m : ℝ) - Real.log (σ 0 N_star : ℝ) =
              Real.log ((σ 0 M_m : ℝ) / (σ 0 N_star : ℝ)) :=
          (Real.log_div hσM_pos.ne' hσN_pos.ne').symm
        have hhk : (h : ℝ) = (m : ℝ) * (v : ℝ) ∧ (k : ℝ) = (m : ℝ) * (u : ℝ) := by
          dsimp [h, k]; constructor <;> push_cast <;> ring
        have hstep_cancel :
            (m : ℝ) * η * Real.log 2 =
              ε * ((k : ℝ) * Real.log x) - ε * ((h : ℝ) * Real.log x_2) := by
          calc (m : ℝ) * η * Real.log 2
              = ((m : ℝ) * (u : ℝ)) * Real.log 2 - ((m : ℝ) * (v : ℝ)) * (θ * Real.log 2) := by
                rw [hη_val]; ring
            _ = (k : ℝ) * (ε * Real.log x) - (h : ℝ) * (ε * Real.log x_2) := by
                rw [← hhk.1, ← hhk.2, ← hlog32_eq, ← hlogx2, ← hlogx]
            _ = ε * ((k : ℝ) * Real.log x) - ε * ((h : ℝ) * Real.log x_2) := by ring
        rw [hMm_ben_eq, hdiv_log, hlog_σ_diff, hstep_cancel, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, hSu_card, hSd_card,
          nsmul_eq_mul, nsmul_eq_mul]
        ring
      have hben_le : benefit ε M_m ≤ 8 * x ^ (-γ) := by
        rw [hben_decomp]
        have hsum8 :
            ε * (∑ P ∈ S_up_x, (Real.log (P : ℝ) - Real.log x)) +
                ε * (∑ q ∈ S_down, (Real.log x_2 - Real.log (q : ℝ))) ≤
              8 * ((H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀))) := by
          calc ε * (∑ P ∈ S_up_x, (Real.log (P : ℝ) - Real.log x)) +
                ε * (∑ q ∈ S_down, (Real.log x_2 - Real.log (q : ℝ)))
              = ε * ((∑ P ∈ S_up_x, (Real.log (P : ℝ) - Real.log x)) +
                  (∑ q ∈ S_down, (Real.log x_2 - Real.log (q : ℝ)))) := by ring
            _ ≤ ε * (8 * ((H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)))) :=
                mul_le_mul_of_nonneg_left (by linarith only [hsum_up_le, hsum_down_le]) hε.le
            _ ≤ 1 * (8 * ((H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)))) :=
                mul_le_mul_of_nonneg_right (hε_le_fifth.trans (by norm_num)) (by positivity)
            _ = 8 * ((H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀))) := one_mul _
        exact hsum8.trans (mul_le_mul_of_nonneg_left hH2_bound (by norm_num))
      exact ⟨M_m, hMm_one, hlog_σ_diff, hben_le⟩
    · -- Case 1 (`u < v * θ`, so `η = v * θ - u`): divide by `k` primes below `x - 1`,
      -- multiply by `h` primes above `x_2`
      have hη_val : η = (v : ℝ) * θ - (u : ℝ) := by
        rw [hη_eq, abs_of_pos (by linarith)]
      have hshort_up : 2 * (h : ℝ) * x_2 ^ τ₀ ≤ x_2 / 2 := by
        have h1 : 2 * (h : ℝ) * x_2 ^ τ₀ ≤ 2 * (H : ℝ) * x_2 ^ τ₀ := by gcongr
        linarith
      obtain ⟨S_up, hSu_card, hSu⟩ :=
        exists_finset_primes_above_of_shortInterval hτ₀_pos hτ₀_lt hshort
          (y := x_2) (by linarith) (by linarith) h hshort_up
      have hshort_down : 2 * (k : ℝ) * (x - 1) ^ τ₀ ≤ (x - 1) / 2 := by
        have hr : (x - 1) ^ τ₀ ≤ x ^ τ₀ :=
          Real.rpow_le_rpow (by linarith) (by linarith) hτ₀_pos.le
        have h1 : 2 * (k : ℝ) * (x - 1) ^ τ₀ ≤ 2 * (H : ℝ) * x ^ τ₀ := by
          calc 2 * (k : ℝ) * (x - 1) ^ τ₀ ≤ 2 * (H : ℝ) * (x - 1) ^ τ₀ := by gcongr
            _ ≤ 2 * (H : ℝ) * x ^ τ₀ := by gcongr
        linarith
      obtain ⟨S_down_x, hSd_card, hSd⟩ :=
        exists_finset_primes_below_of_shortInterval hτ₀_pos hshort
          (y := x - 1) (by linarith) (by dsimp [Y₀] at hx2_ge_Y; linarith) k hshort_down
      have hSu_prime : ∀ Q ∈ S_up, Q.Prime := fun Q hQ => (hSu Q hQ).1
      have hSd_prime : ∀ p ∈ S_down_x, p.Prime := fun p hp => (hSd p hp).1
      have hSu_upper : ∀ Q ∈ S_up, (Q : ℝ) ≤ (9 / 8 : ℝ) * x_2 := by
        intro Q hQ
        have hle := (hSu Q hQ).2.2
        have h1 : 2 * (h : ℝ) * x_2 ^ τ₀ ≤ 2 * (H : ℝ) * x_2 ^ τ₀ := by gcongr
        linarith
      have hSd_lower : ∀ p ∈ S_down_x, (3 / 4 : ℝ) * x < (p : ℝ) := by
        intro p hp
        have hgt := (hSd p hp).2.1
        have hr : (x - 1) ^ τ₀ ≤ x ^ τ₀ :=
          Real.rpow_le_rpow (by linarith) (by linarith) hτ₀_pos.le
        have h1 : 2 * (k : ℝ) * (x - 1) ^ τ₀ ≤ 2 * (H : ℝ) * x ^ τ₀ := by
          calc 2 * (k : ℝ) * (x - 1) ^ τ₀ ≤ 2 * (H : ℝ) * (x - 1) ^ τ₀ := by gcongr
            _ ≤ 2 * (H : ℝ) * x ^ τ₀ := by gcongr
        linarith
      have hdisj : Disjoint S_up S_down_x := by
        rw [Finset.disjoint_left]
        intro Q hQ1 hQ2
        have h1 := hSu_upper Q hQ1
        have h2 := hSd_lower Q hQ2
        linarith
      have hSu_fac1 : ∀ Q ∈ S_up, N_star.factorization Q = 1 := by
        intro Q hQ
        have h1 := hSu_upper Q hQ
        exact hN_zero.factorization_eq_one_of_between hε (hSu_prime Q hQ)
          (hSu Q hQ).2.1 (by linarith)
      have hSd_fac1 : ∀ p ∈ S_down_x, N_star.factorization p = 1 := by
        intro p hp
        have h1 := hSd_lower p hp
        have h2 := (hSd p hp).2.2
        exact hN_zero.factorization_eq_one_of_between hε (hSd_prime p hp)
          (by linarith) (by linarith)
      have hSd_dvd : ∀ p ∈ S_down_x, p ∣ N_star := fun p hp =>
        ((hSd_prime p hp).dvd_iff_one_le_factorization hN_ne0).mpr (by rw [hSd_fac1 p hp])
      set M_m := (N_star / ∏ p ∈ S_down_x, p) * ∏ Q ∈ S_up, Q
      obtain ⟨hMm_one, hMm_ben_eq⟩ :=
        benefit_perturbation_of_zeroBenefit hε hN_zero.1 hN_zero.2.1
          hSu_prime hSd_prime hSd_dvd
      have hPSd_dvd : (∏ p ∈ S_down_x, p) ∣ N_star :=
        prod_primes_dvd_of_forall_dvd hSd_prime hSd_dvd
      have hdiv_pos : 0 < N_star / ∏ p ∈ S_down_x, p :=
        Nat.div_pos (Nat.le_of_dvd hN_zero.1 hPSd_dvd)
          (Finset.prod_pos fun p hp => (hSd_prime p hp).pos)
      have hSu_fac_div : ∀ Q ∈ S_up, (N_star / ∏ p ∈ S_down_x, p).factorization Q = 1 := by
        intro Q hQ
        have hnot : Q ∉ S_down_x := Finset.disjoint_left.mp hdisj hQ
        rw [Nat.factorization_div hPSd_dvd, Finsupp.tsub_apply,
          factorization_prod_primes_eq_zero_of_notMem hSd_prime hnot, Nat.sub_zero]
        exact hSu_fac1 Q hQ
      have hσ_mul : 2 ^ h * σ 0 M_m = 3 ^ h * σ 0 (N_star / ∏ p ∈ S_down_x, p) := by
        have := two_pow_mul_sigma_zero_mul_prod_primes_of_forall_eq_one hdiv_pos.ne'
          hSu_prime hSu_fac_div
        rwa [hSu_card] at this
      have hσ_div : 2 ^ k * σ 0 (N_star / ∏ p ∈ S_down_x, p) = σ 0 N_star := by
        have := two_pow_mul_sigma_zero_div_prod_primes_of_forall_eq_one hN_ne0
          hSd_prime hSd_fac1
        rwa [hSd_card] at this
      have hσ_rel : 2 ^ h * 2 ^ k * σ 0 M_m = 3 ^ h * σ 0 N_star := by
        calc 2 ^ h * 2 ^ k * σ 0 M_m
            = 2 ^ k * (2 ^ h * σ 0 M_m) := by ring
          _ = 2 ^ k * (3 ^ h * σ 0 (N_star / ∏ p ∈ S_down_x, p)) := by rw [hσ_mul]
          _ = 3 ^ h * (2 ^ k * σ 0 (N_star / ∏ p ∈ S_down_x, p)) := by ring
          _ = 3 ^ h * σ 0 N_star := by rw [hσ_div]
      have hlog_σ_diff :
          Real.log ((σ 0 M_m : ℝ) / (σ 0 N_star : ℝ)) = (m : ℝ) * η * Real.log 2 := by
        have hσM_pos : (0 : ℝ) < (σ 0 M_m : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hMm_one)
        have hcast : ((2 ^ h * 2 ^ k * σ 0 M_m : ℕ) : ℝ) = ((3 ^ h * σ 0 N_star : ℕ) : ℝ) :=
          congrArg Nat.cast hσ_rel
        have hlog := congrArg Real.log hcast
        push_cast at hlog
        rw [Real.log_mul (by positivity) hσM_pos.ne',
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) hσN_pos.ne',
          Real.log_pow, Real.log_pow, Real.log_pow] at hlog
        have hlog32_sub : Real.log 3 - Real.log 2 = Real.log (3 / 2) :=
          (Real.log_div (by norm_num) (by norm_num)).symm
        have hhk : (h : ℝ) = (m : ℝ) * (v : ℝ) ∧ (k : ℝ) = (m : ℝ) * (u : ℝ) := by
          dsimp [h, k]; constructor <;> push_cast <;> ring
        have hsub :
            Real.log (σ 0 M_m : ℝ) - Real.log (σ 0 N_star : ℝ) =
              (h : ℝ) * (Real.log 3 - Real.log 2) - (k : ℝ) * Real.log 2 := by
          linarith only [hlog]
        rw [Real.log_div hσM_pos.ne' hσN_pos.ne', hsub, hlog32_sub, hlog32_eq,
          hhk.1, hhk.2, hη_val]
        ring
      -- Bound `benefit ε M_m ≤ 8 * x ^ (-γ)`
      have hsum_up_le :
          ∑ Q ∈ S_up, (Real.log (Q : ℝ) - Real.log x_2) ≤
            2 * (H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)) := by
        have hpt : ∀ Q ∈ S_up,
            Real.log (Q : ℝ) - Real.log x_2 ≤ 2 * (H : ℝ) * x_2 ^ (-(1 - τ₀)) := by
          intro Q hQ
          obtain ⟨_, hQ_gt, hQ_le⟩ := hSu Q hQ
          have h1 : Real.log ((Q : ℝ) / x_2) ≤ (Q : ℝ) / x_2 - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
          rw [Real.log_div (by linarith) (by linarith)] at h1
          have hkH : 2 * (h : ℝ) * x_2 ^ τ₀ ≤ 2 * (H : ℝ) * x_2 ^ τ₀ := by gcongr
          have hx2_eq_τ : x_2 ^ τ₀ / x_2 = x_2 ^ (-(1 - τ₀)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one x_2, ← Real.rpow_add (by linarith)]
            congr 1; ring
          have hdiv : ((Q : ℝ) - x_2) / x_2 ≤ (2 * (H : ℝ) * x_2 ^ τ₀) / x_2 :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
          have hrew1 : (Q : ℝ) / x_2 - 1 = ((Q : ℝ) - x_2) / x_2 := by
            field_simp [(by linarith : x_2 ≠ 0)]
          have hrew2 : (2 * (H : ℝ) * x_2 ^ τ₀) / x_2 = 2 * (H : ℝ) * (x_2 ^ τ₀ / x_2) := by
            ring
          rw [hrew1] at h1
          exact h1.trans (hdiv.trans_eq (hrew2.trans (by rw [hx2_eq_τ])))
        calc ∑ Q ∈ S_up, (Real.log (Q : ℝ) - Real.log x_2)
            ≤ ∑ _Q ∈ S_up, (2 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := Finset.sum_le_sum hpt
          _ = (h : ℝ) * (2 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := by
              rw [Finset.sum_const, hSu_card, nsmul_eq_mul]
          _ ≤ (H : ℝ) * (2 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := by gcongr
          _ = 2 * (H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)) := by ring
      have hsum_down_le :
          ∑ p ∈ S_down_x, (Real.log x - Real.log (p : ℝ)) ≤
            6 * (H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)) := by
        have h1_le_xτ : (1 : ℝ) ≤ x ^ τ₀ := Real.one_le_rpow (by linarith) hτ₀_pos.le
        have hpt : ∀ p ∈ S_down_x,
            Real.log x - Real.log (p : ℝ) ≤ 6 * (H : ℝ) * x_2 ^ (-(1 - τ₀)) := by
          intro p hp
          obtain ⟨hp_p, hp_gt, hp_le⟩ := hSd p hp
          have hr : (x - 1) ^ τ₀ ≤ x ^ τ₀ :=
            Real.rpow_le_rpow (by linarith) (by linarith) hτ₀_pos.le
          have h2k : 2 * (k : ℝ) * (x - 1) ^ τ₀ ≤ 2 * (H : ℝ) * x ^ τ₀ := by
            calc 2 * (k : ℝ) * (x - 1) ^ τ₀ ≤ 2 * (H : ℝ) * (x - 1) ^ τ₀ := by gcongr
              _ ≤ 2 * (H : ℝ) * x ^ τ₀ := by gcongr
          have hp_ge_half : x / 2 ≤ (p : ℝ) := by linarith
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_p.pos
          have h1 : Real.log (x / (p : ℝ)) ≤ x / (p : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hx_pos hp_pos)
          rw [Real.log_div hx_pos.ne' hp_pos.ne'] at h1
          have h2 : x / (p : ℝ) - 1 ≤ 2 * (x - (p : ℝ)) / x := by
            have hrew : x / (p : ℝ) - 1 = (x - (p : ℝ)) / (p : ℝ) := by
              field_simp [hp_pos.ne']
            rw [hrew]
            have hdiv := div_le_div_of_nonneg_left (show 0 ≤ x - (p : ℝ) by linarith)
              (by linarith : 0 < x / 2) hp_ge_half
            have hrew2 : (x - (p : ℝ)) / (x / 2) = 2 * (x - (p : ℝ)) / x := by ring
            exact hdiv.trans_eq hrew2
          have hgap : x - (p : ℝ) ≤ 3 * (H : ℝ) * x ^ τ₀ := by
            have hH1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH_ge1
            have : (1 : ℝ) ≤ (H : ℝ) * x ^ τ₀ := one_le_mul_of_one_le_of_one_le hH1 h1_le_xτ
            linarith
          have hx_eq_τ : x ^ τ₀ / x = x ^ (-(1 - τ₀)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]
            congr 1; ring
          have h3 : x ^ (-(1 - τ₀)) ≤ x_2 ^ (-(1 - τ₀)) := by
            rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (by linarith)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
              (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
          calc Real.log x - Real.log (p : ℝ)
              ≤ 2 * (x - (p : ℝ)) / x := h1.trans h2
            _ ≤ 2 * (3 * (H : ℝ) * x ^ τ₀) / x :=
                div_le_div_of_nonneg_right (by linarith) hx_pos.le
            _ = 6 * (H : ℝ) * (x ^ τ₀ / x) := by ring
            _ = 6 * (H : ℝ) * x ^ (-(1 - τ₀)) := by rw [hx_eq_τ]
            _ ≤ 6 * (H : ℝ) * x_2 ^ (-(1 - τ₀)) := by gcongr
        calc ∑ p ∈ S_down_x, (Real.log x - Real.log (p : ℝ))
            ≤ ∑ _p ∈ S_down_x, (6 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := Finset.sum_le_sum hpt
          _ = (k : ℝ) * (6 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := by
              rw [Finset.sum_const, hSd_card, nsmul_eq_mul]
          _ ≤ (H : ℝ) * (6 * (H : ℝ) * x_2 ^ (-(1 - τ₀))) := by gcongr
          _ = 6 * (H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)) := by ring
      have hben_decomp :
          benefit ε M_m =
            ε * (∑ Q ∈ S_up, (Real.log (Q : ℝ) - Real.log x_2)) +
              ε * (∑ p ∈ S_down_x, (Real.log x - Real.log (p : ℝ))) := by
        have hσM_pos : (0 : ℝ) < (σ 0 M_m : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hMm_one)
        have hdiv_log :
            Real.log (σ 0 M_m : ℝ) - Real.log (σ 0 N_star : ℝ) =
              Real.log ((σ 0 M_m : ℝ) / (σ 0 N_star : ℝ)) :=
          (Real.log_div hσM_pos.ne' hσN_pos.ne').symm
        have hhk : (h : ℝ) = (m : ℝ) * (v : ℝ) ∧ (k : ℝ) = (m : ℝ) * (u : ℝ) := by
          dsimp [h, k]; constructor <;> push_cast <;> ring
        have hstep_cancel :
            (m : ℝ) * η * Real.log 2 =
              ε * ((h : ℝ) * Real.log x_2) - ε * ((k : ℝ) * Real.log x) := by
          calc (m : ℝ) * η * Real.log 2
              = ((m : ℝ) * (v : ℝ)) * (θ * Real.log 2) - ((m : ℝ) * (u : ℝ)) * Real.log 2 := by
                rw [hη_val]; ring
            _ = (h : ℝ) * (ε * Real.log x_2) - (k : ℝ) * (ε * Real.log x) := by
                rw [← hhk.1, ← hhk.2, ← hlog32_eq, ← hlogx2, ← hlogx]
            _ = ε * ((h : ℝ) * Real.log x_2) - ε * ((k : ℝ) * Real.log x) := by ring
        rw [hMm_ben_eq, hdiv_log, hlog_σ_diff, hstep_cancel, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, hSu_card, hSd_card,
          nsmul_eq_mul, nsmul_eq_mul]
        ring
      have hben_le : benefit ε M_m ≤ 8 * x ^ (-γ) := by
        rw [hben_decomp]
        have hsum8 :
            ε * (∑ Q ∈ S_up, (Real.log (Q : ℝ) - Real.log x_2)) +
                ε * (∑ p ∈ S_down_x, (Real.log x - Real.log (p : ℝ))) ≤
              8 * ((H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀))) := by
          calc ε * (∑ Q ∈ S_up, (Real.log (Q : ℝ) - Real.log x_2)) +
                ε * (∑ p ∈ S_down_x, (Real.log x - Real.log (p : ℝ)))
              = ε * ((∑ Q ∈ S_up, (Real.log (Q : ℝ) - Real.log x_2)) +
                  (∑ p ∈ S_down_x, (Real.log x - Real.log (p : ℝ)))) := by ring
            _ ≤ ε * (8 * ((H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)))) :=
                mul_le_mul_of_nonneg_left (by linarith only [hsum_up_le, hsum_down_le]) hε.le
            _ ≤ 1 * (8 * ((H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀)))) :=
                mul_le_mul_of_nonneg_right (hε_le_fifth.trans (by norm_num)) (by positivity)
            _ = 8 * ((H : ℝ) ^ (2 : ℕ) * x_2 ^ (-(1 - τ₀))) := one_mul _
        exact hsum8.trans (mul_le_mul_of_nonneg_left hH2_bound (by norm_num))
      exact ⟨M_m, hMm_one, hlog_σ_diff, hben_le⟩
  -- Bracket `σ 0 A` directly at closed-form index `m := ⌊log(σ 0 A / σ 0 N*) / (η * log 2)⌋₊`
  set δ_A : ℝ := Real.log ((σ 0 A : ℝ) / (σ 0 N_star : ℝ))
  have hσA_pos : (0 : ℝ) < (σ 0 A : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hA.1)
  have hδA_nn : 0 ≤ δ_A := by
    dsimp [δ_A]
    exact Real.log_nonneg ((one_le_div hσN_pos).mpr (Nat.cast_le.mpr hσ_low))
  have hδA_le : δ_A ≤ 2 * Real.log 2 := by
    dsimp [δ_A]
    have hq4 : (σ 0 A : ℝ) / (σ 0 N_star : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hσN_pos]
      exact_mod_cast hσ_high
    calc Real.log ((σ 0 A : ℝ) / (σ 0 N_star : ℝ))
        ≤ Real.log 4 := Real.log_le_log (div_pos hσA_pos hσN_pos) hq4
      _ = 2 * Real.log 2 := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]
          norm_num
  have hstep_pos : 0 < η * Real.log 2 := mul_pos hη_pos hlog2_pos
  let m : ℕ := ⌊δ_A / (η * Real.log 2)⌋₊
  have hm1_le_M₂ : m + 1 ≤ M₂ := by
    have hdiv_le : δ_A / (η * Real.log 2) ≤ 2 / η := by
      rw [div_le_div_iff₀ hstep_pos hη_pos]
      calc δ_A * η ≤ (2 * Real.log 2) * η := mul_le_mul_of_nonneg_right hδA_le hη_pos.le
        _ = 2 * (η * Real.log 2) := by ring
    have hm_lt : (m : ℝ) < (M₂ : ℝ) := by
      calc (m : ℝ) ≤ δ_A / (η * Real.log 2) := Nat.floor_le (by positivity)
        _ ≤ 2 / η := hdiv_le
        _ < (M₂ : ℝ) := (div_lt_iff₀ hη_pos).mpr hM₂η_gt2
    have : m < M₂ := Nat.cast_lt.mp hm_lt
    omega
  obtain ⟨M_low, hMlow_one, hMlow_log, _⟩ := hexists_mesh_point m (by omega)
  obtain ⟨M_high, hMhigh_one, hMhigh_log, hMhigh_ben⟩ := hexists_mesh_point (m + 1) hm1_le_M₂
  have hσ_Mlow_le : σ 0 M_low ≤ σ 0 A := by
    have hfl : (m : ℝ) * (η * Real.log 2) ≤ δ_A :=
      (le_div_iff₀ hstep_pos).mp (Nat.floor_le (by positivity))
    have hlog_le :
        Real.log ((σ 0 M_low : ℝ) / (σ 0 N_star : ℝ)) ≤
          Real.log ((σ 0 A : ℝ) / (σ 0 N_star : ℝ)) := by
      rw [hMlow_log]
      linarith
    have hMlow_pos : (0 : ℝ) < (σ 0 M_low : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hMlow_one)
    have hq_le : (σ 0 M_low : ℝ) / (σ 0 N_star : ℝ) ≤ (σ 0 A : ℝ) / (σ 0 N_star : ℝ) :=
      (Real.log_le_log_iff (div_pos hMlow_pos hσN_pos) (div_pos hσA_pos hσN_pos)).mp hlog_le
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right hσN_pos).mp hq_le)
  have hσ_A_le_Mhigh : σ 0 A ≤ σ 0 M_high := by
    have hgt : δ_A < ((m + 1 : ℕ) : ℝ) * (η * Real.log 2) := by
      have h1 : δ_A / (η * Real.log 2) < (m : ℝ) + 1 :=
        Nat.lt_floor_add_one (δ_A / (η * Real.log 2))
      push_cast
      exact (div_lt_iff₀ hstep_pos).mp h1
    have hlog_lt :
        Real.log ((σ 0 A : ℝ) / (σ 0 N_star : ℝ)) ≤
          Real.log ((σ 0 M_high : ℝ) / (σ 0 N_star : ℝ)) := by
      rw [hMhigh_log]
      linarith
    have hMhigh_pos : (0 : ℝ) < (σ 0 M_high : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hMhigh_one)
    have hq_le : (σ 0 A : ℝ) / (σ 0 N_star : ℝ) ≤ (σ 0 M_high : ℝ) / (σ 0 N_star : ℝ) :=
      (Real.log_le_log_iff (div_pos hσA_pos hσN_pos) (div_pos hMhigh_pos hσN_pos)).mp hlog_lt
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right hσN_pos).mp hq_le)
  have hprop2 := nicolas_prop_2 hε hA hMlow_one hMhigh_one hσ_Mlow_le hσ_A_le_Mhigh
  have hlog_step_eq :
      Real.log ((σ 0 M_high : ℝ) / (σ 0 M_low : ℝ)) = η * Real.log 2 := by
    have hMlow_pos : (0 : ℝ) < (σ 0 M_low : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hMlow_one)
    have hMhigh_pos : (0 : ℝ) < (σ 0 M_high : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hMhigh_one)
    have hquot :
        (σ 0 M_high : ℝ) / (σ 0 M_low : ℝ) =
          ((σ 0 M_high : ℝ) / (σ 0 N_star : ℝ)) / ((σ 0 M_low : ℝ) / (σ 0 N_star : ℝ)) := by
      field_simp [hMlow_pos.ne', hσN_pos.ne']
    rw [hquot, Real.log_div (by positivity) (by positivity), hMhigh_log, hMlow_log]
    push_cast
    ring
  rw [hlog_step_eq] at hprop2
  calc benefit ε A
      ≤ benefit ε M_high + η * Real.log 2 := hprop2
    _ ≤ 8 * x ^ (-γ) + (2 * Real.log 2 * (c₁ / 6) ^ (-(1 / 7 : ℝ))) * x ^ (-γ) :=
        add_le_add hMhigh_ben hη_step_bound
    _ = C₁ * x ^ (-γ) := by dsimp [C₁]; ring

/-- **Nicolas (1971), Théorème 1 (Polynomial Benefit Decay):**
Assuming `ShortIntervalPrimeHypothesis`, there exist `γ > 0` and `C₁ > 0` such that for all
sufficiently small `ε > 0` and every highly composite `A` with
`superiorHCN ε ≤ A ≤ superiorHCN ε * nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊`,
`benefit ε A ≤ C₁ * ((2 : ℝ) ^ (1 / ε)) ^ (-γ)`. -/
theorem nicolas_theorem_1_of_shortInterval (h_short : ShortIntervalPrimeHypothesis) :
    ∃ γ C₁ : ℝ, 0 < γ ∧ 0 < C₁ ∧
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ A : ℕ, IsHighlyComposite A →
          superiorHCN ε ≤ A →
          A ≤ superiorHCN ε * nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊ →
          benefit ε A ≤ C₁ * ((2 : ℝ) ^ (1 / ε)) ^ (-γ) := by
  obtain ⟨γ, C₁, X₁, hγ_pos, hC₁_pos, hX₁_6M, hband⟩ := zeroBenefit_band_benefit_bound h_short
  obtain ⟨τ₀, _, hτ₀_lt, hshort_ev⟩ := h_short
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hshort_ev
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  --note `γ ≤ 1 - τ₀` holds when `γ = min ...`? Let's take `γ' := min γ ((1 - τ₀) / 2)` so `x ^ (τ₀ - 1) ≤ x ^ (-γ')`!
  let γ' : ℝ := min γ ((1 - τ₀) / 2)
  have hγ'_pos : 0 < γ' := lt_min hγ_pos (by linarith)
  let X₂ : ℝ := max X₁ (max Y₀ ((4 : ℝ) ^ (2 / (1 - τ₀))))
  have hX₂_gt1 : 1 < X₂ := by
    have : 6000000 ≤ X₂ := hX₁_6M.trans (le_max_left _ _)
    linarith
  let ε_max : ℝ := min (1 / 2) (Real.log 2 / Real.log X₂)
  have hε_max_pos : 0 < ε_max :=
    lt_min (by norm_num) (div_pos hlog2 (Real.log_pos hX₂_gt1))
  refine ⟨γ', max C₁ 1, hγ'_pos, lt_max_of_lt_left hC₁_pos, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds hε_max_pos] with ε hε_lt hε_mem A hA hNA hANP
  have hε : 0 < ε := hε_mem
  set x : ℝ := (2 : ℝ) ^ (1 / ε)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos two_pos _
  have hX₂_le_x : X₂ ≤ x := by
    have hε_le : ε ≤ Real.log 2 / Real.log X₂ := hε_lt.le.trans (min_le_right _ _)
    have hlogX_pos : 0 < Real.log X₂ := Real.log_pos hX₂_gt1
    have h1 : Real.log X₂ ≤ (1 / ε) * Real.log 2 := by
      have := (le_div_iff₀ hlogX_pos).mp hε_le
      rw [one_div_mul_eq_div, le_div_iff₀ hε]
      linarith
    have hlogx : Real.log x = (1 / ε) * Real.log 2 := Real.log_rpow two_pos _
    rw [← Real.exp_log (zero_lt_one.trans hX₂_gt1), ← Real.exp_log hx_pos]
    exact Real.exp_le_exp.mpr (h1.trans_eq hlogx.symm)
  have hX₁_le_x : X₁ ≤ x := (le_max_left _ _).trans hX₂_le_x
  have hx1 : 1 ≤ x := by linarith [hX₁_6M]
  set N := superiorHCN ε
  set P := nextPrime ⌊x⌋₊
  have hN_pos : 0 < N := superiorHCN_pos ε
  have hP_prime : P.Prime := nextPrime_prime ⌊x⌋₊
  have hP_gt : ⌊x⌋₊ < P := lt_nextPrime ⌊x⌋₊
  have hP_ndvd : ¬ P ∣ N := by
    intro hdvd
    have hmem : P ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hP_prime, hdvd, hN_pos.ne'⟩
    rw [primeFactors_superiorHCN hε, Nat.mem_primesLE] at hmem
    change P ≤ ⌊x⌋₊ ∧ P.Prime at hmem
    omega
  have hσ_NP : σ 0 (N * P) = 2 * σ 0 N :=
    sigma_zero_mul_prime_of_not_dvd hN_pos.ne' hP_prime hP_ndvd
  have hσN_le_A : σ 0 N ≤ σ 0 A := by
    rcases eq_or_lt_of_le hNA with rfl | hlt
    · exact le_rfl
    · exact (hA.2 N hN_pos hlt).le
  rcases le_or_gt (σ 0 A) (2 * σ 0 N) with hσ_le2 | hσ_gt2
  · have hσ_le4 : σ 0 A ≤ 4 * σ 0 (superiorHCN ε) := by
      change σ 0 A ≤ 4 * σ 0 N
      omega
    have hben := hband hε hX₁_le_x (isZeroBenefit_superiorHCN hε) hA hσN_le_A hσ_le4
    have hrpow_le : x ^ (-γ) ≤ x ^ (-γ') := by
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      exact neg_le_neg (min_le_left _ _)
    calc benefit ε A
        ≤ C₁ * x ^ (-γ) := hben
      _ ≤ max C₁ 1 * x ^ (-γ') :=
          mul_le_mul (le_max_left _ _) hrpow_le (by positivity)
            (le_trans hC₁_pos.le (le_max_left _ _))
  · -- When `σ 0 (N * P) < σ 0 A` and `A ≤ N * P`, `benefit ε A < benefit ε (N * P)`
    obtain ⟨p_sh, hp_sh_prime, hp_sh_gt, hp_sh_le⟩ :=
      hY₀ x (((le_max_left _ _).trans (le_max_right _ _)).trans hX₂_le_x)
    have hfl_lt_psh : ⌊x⌋₊ < p_sh := by
      have hnot : ¬ (p_sh ≤ ⌊x⌋₊) := by
        rw [Nat.le_floor_iff hx_pos.le]
        linarith
      omega
    have hP_le_sh : (P : ℝ) ≤ x + x ^ τ₀ :=
      (Nat.cast_le.mpr (nextPrime_le_of_prime hfl_lt_psh hp_sh_prime)).trans hp_sh_le
    have hNP_one : 1 ≤ N * P := Nat.mul_pos hN_pos hP_prime.pos
    have hlogx : ε * Real.log x = Real.log 2 := by
      dsimp [x]; rw [Real.log_rpow two_pos]; field_simp [hε.ne']
    have hben_NP : benefit ε (N * P) ≤ x ^ (-(1 - τ₀)) := by
      rw [benefit_eq_log_objective_sub hε hNP_one, show superiorHCN ε = N from rfl, hσ_NP]
      have hσN_pos : (0 : ℝ) < (σ 0 N : ℝ) := Nat.cast_pos.mpr (sigma_zero_pos hN_pos)
      have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hP_rpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_prime.pos
      push_cast
      rw [Real.log_mul two_ne_zero hσN_pos.ne', Real.log_mul hN_rpos.ne' hP_rpos.ne']
      have hsimp :
          (Real.log (σ 0 N : ℝ) - ε * Real.log (N : ℝ)) -
              ((Real.log 2 + Real.log (σ 0 N : ℝ)) - ε * (Real.log (N : ℝ) + Real.log (P : ℝ))) =
            ε * (Real.log (P : ℝ) - Real.log x) := by
        rw [← hlogx]; ring
      rw [hsimp]
      have hlogP : Real.log (P : ℝ) - Real.log x ≤ x ^ (-(1 - τ₀)) := by
        have h1 : Real.log ((P : ℝ) / x) ≤ (P : ℝ) / x - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hP_rpos hx_pos)
        rw [Real.log_div hP_rpos.ne' hx_pos.ne'] at h1
        have h2 : (P : ℝ) / x - 1 ≤ x ^ τ₀ / x := by
          have : (P : ℝ) / x - 1 = ((P : ℝ) - x) / x := by field_simp [hx_pos.ne']
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) hx_pos.le
        have h3 : x ^ τ₀ / x = x ^ (-(1 - τ₀)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]
          congr 1; ring
        exact h1.trans (h2.trans_eq h3)
      have hε_le1 : ε ≤ 1 := (hε_lt.le.trans (min_le_left _ _)).trans (by norm_num)
      calc ε * (Real.log (P : ℝ) - Real.log x)
          ≤ ε * x ^ (-(1 - τ₀)) := mul_le_mul_of_nonneg_left hlogP hε.le
        _ ≤ 1 * x ^ (-(1 - τ₀)) := mul_le_mul_of_nonneg_right hε_le1 (by positivity)
        _ = x ^ (-(1 - τ₀)) := one_mul _
    have hben_A_lt : benefit ε A ≤ benefit ε (N * P) := by
      rw [benefit_eq_log_objective_sub hε hA.1, benefit_eq_log_objective_sub hε hNP_one]
      have hlogA : Real.log (A : ℝ) ≤ Real.log ((N * P : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hA.pos) (Nat.cast_le.mpr hANP)
      have hlogσ : Real.log (σ 0 (N * P) : ℝ) ≤ Real.log (σ 0 A : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (sigma_zero_pos hNP_one))
          (Nat.cast_le.mpr (by rw [hσ_NP]; omega))
      have hmulA : ε * Real.log (A : ℝ) ≤ ε * Real.log ((N * P : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlogA hε.le
      linarith only [hlogσ, hmulA]
    have hrpow_le : x ^ (-(1 - τ₀)) ≤ x ^ (-γ') := by
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have : γ' ≤ (1 - τ₀) / 2 := min_le_right _ _
      linarith
    calc benefit ε A
        ≤ x ^ (-γ') := (hben_A_lt.trans hben_NP).trans hrpow_le
      _ = 1 * x ^ (-γ') := (one_mul _).symm
      _ ≤ max C₁ 1 * x ^ (-γ') :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### 4. Nicolas Propositions 5–6 & Generalized Théorème 3 (Divisor-Band Profile Count) -/

private theorem half_mul_le_log_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have h1u_pos : 0 < 1 + u := by linarith
  have h1 : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
  rw [Real.log_inv] at h1
  have h2 : u / 2 ≤ 1 - (1 + u)⁻¹ := by
    rw [inv_eq_one_div, one_sub_div h1u_pos.ne', le_div_iff₀ h1u_pos]
    nlinarith
  linarith

private theorem exp_le_one_add_two_mul_local {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    Real.exp z ≤ 1 + 2 * z := by
  have h1 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have hexp_pos : 0 < Real.exp z := Real.exp_pos z
  have hmul : (1 - z) * Real.exp z ≤ 1 := by
    calc (1 - z) * Real.exp z
        ≤ Real.exp (-z) * Real.exp z := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = Real.exp (-z + z) := (Real.exp_add (-z) z).symm
      _ = 1 := by simp
  have hquad : 1 ≤ (1 - z) * (1 + 2 * z) := by nlinarith
  exact le_of_mul_le_mul_left (hmul.trans hquad) (by linarith)

/-- **Nicolas (1971), Proposition 5 (Uniform Exponent Localization `|v_p(A) - optExp ε p| ≤ 1`):**
Whenever `benefit ε A ≤ C₁ * x ^ (-γ)` and `x = (2 : ℝ) ^ (1 / ε)` exceeds an explicit threshold
depending only on `(γ, C₁)`, every prime `p` satisfies
`A.factorization p ≤ optExp ε p + 1` and `optExp ε p ≤ A.factorization p + 1`
(and `(optExp ε p : ℝ) ≤ 3 * Real.log x`). -/
theorem nicolas_prop_5_of_benefit_bound {γ C₁ : ℝ} (hγ : 0 < γ) (hC₁ : 0 < C₁)
    {ε : ℝ} (hε : 0 < ε) {A : ℕ}
    (hx_ge : max 16 ((512 * C₁ / γ ^ (2 : ℕ) + 2) ^ (2 / γ)) ≤ (2 : ℝ) ^ (1 / ε))
    (hben : benefit ε A ≤ C₁ * ((2 : ℝ) ^ (1 / ε)) ^ (-γ))
    {p : ℕ} (hp : p.Prime) :
    A.factorization p ≤ optExp ε p + 1 ∧
      optExp ε p ≤ A.factorization p + 1 ∧
      (optExp ε p : ℝ) ≤ 3 * Real.log ((2 : ℝ) ^ (1 / ε)) := by
  set x : ℝ := (2 : ℝ) ^ (1 / ε)
  have hx16 : (16 : ℝ) ≤ x := (le_max_left _ _).trans hx_ge
  have hx_pos : 0 < x := by linarith
  have hlog2_gt : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_eq : Real.log x = (1 / ε) * Real.log 2 := Real.log_rpow two_pos _
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ x := by norm_num; exact hx16
    have h := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hopt_le3 : (optExp ε p : ℝ) ≤ 3 * Real.log x := by
    have h1 := optExp_mul_log_le_one_div hε hp.two_le
    have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.log_le_log two_pos (by exact_mod_cast hp.two_le)
    have h2 : (optExp ε p : ℝ) * Real.log 2 ≤ 1 / ε :=
      (mul_le_mul_of_nonneg_left hlogp_ge (Nat.cast_nonneg _)).trans h1
    have h3 : 1 / ε = Real.log x / Real.log 2 := by
      rw [hlogx_eq]; field_simp [hlog2_pos.ne']
    rw [h3, le_div_iff₀ hlog2_pos] at h2
    have hsq : (1 / 3 : ℝ) ≤ Real.log 2 * Real.log 2 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (optExp ε p)]
  suffices hdist : ¬ (A.factorization p + 2 ≤ optExp ε p ∨ optExp ε p + 2 ≤ A.factorization p) by
    refine ⟨?_, ?_, hopt_le3⟩ <;> omega
  intro hfar
  have hconc := localGain_optExp_sub_ge_of_dist_ge_two hε hp.two_le hfar
  have hsingle :
      localGain ε p (optExp ε p) - localGain ε p (A.factorization p) ≤ benefit ε A := by
    have h := sum_prime_deficits_le_benefit hε A (T := {p})
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hp)
    simpa using h
  have hopt2_le : (optExp ε p : ℝ) + 2 ≤ 4 * Real.log x := by linarith
  set u : ℝ := 1 / (((optExp ε p : ℝ) + 2) ^ (2 : ℕ))
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_le1 : u ≤ 1 := by
    dsimp [u]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (optExp ε p : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hu_ge : 1 / (16 * (Real.log x) ^ (2 : ℕ)) ≤ u := by
    dsimp [u]
    have hsq : ((optExp ε p : ℝ) + 2) ^ (2 : ℕ) ≤ 16 * (Real.log x) ^ (2 : ℕ) := by
      calc ((optExp ε p : ℝ) + 2) ^ (2 : ℕ)
          ≤ (4 * Real.log x) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hopt2_le 2
        _ = 16 * (Real.log x) ^ (2 : ℕ) := by ring
    exact one_div_le_one_div_of_le (by positivity) hsq
  have hlb : 1 / (32 * (Real.log x) ^ (2 : ℕ)) ≤ C₁ * x ^ (-γ) := by
    have hhalf := half_mul_le_log_one_add hu_pos.le hu_le1
    have h1 : 1 / (32 * (Real.log x) ^ (2 : ℕ)) ≤ u / 2 := by
      calc 1 / (32 * (Real.log x) ^ (2 : ℕ))
          = (1 / (16 * (Real.log x) ^ (2 : ℕ))) / 2 := by ring
        _ ≤ u / 2 := by linarith
    exact (h1.trans hhalf).trans (hconc.trans (hsingle.trans hben))
  have hmul_xγ : x ^ γ ≤ 32 * C₁ * (Real.log x) ^ (2 : ℕ) := by
    have hxneg : x ^ (-γ) = (x ^ γ)⁻¹ := Real.rpow_neg hx_pos.le γ
    rw [hxneg, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hx_pos γ)] at hlb
    linarith
  have hlog_rpow : Real.log x ≤ (4 / γ) * x ^ (γ / 4) := by
    have h := Real.log_le_rpow_div hx_pos.le (ε := γ / 4) (by positivity)
    have : x ^ (γ / 4) / (γ / 4) = (4 / γ) * x ^ (γ / 4) := by field_simp [hγ.ne']
    rwa [this] at h
  have h32_le :
      32 * C₁ * (Real.log x) ^ (2 : ℕ) ≤ (512 * C₁ / γ ^ (2 : ℕ)) * x ^ (γ / 2) := by
    have hsq : (Real.log x) ^ (2 : ℕ) ≤ (16 / γ ^ (2 : ℕ)) * x ^ (γ / 2) := by
      calc (Real.log x) ^ (2 : ℕ)
          ≤ ((4 / γ) * x ^ (γ / 4)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hlog_rpow 2
        _ = (16 / γ ^ (2 : ℕ)) * (x ^ (γ / 4)) ^ (2 : ℕ) := by ring
        _ = (16 / γ ^ (2 : ℕ)) * x ^ (γ / 2) := by
            rw [← Real.rpow_natCast (x ^ (γ / 4)) 2, ← Real.rpow_mul hx_pos.le]
            congr 2; ring
    calc 32 * C₁ * (Real.log x) ^ (2 : ℕ)
        ≤ 32 * C₁ * ((16 / γ ^ (2 : ℕ)) * x ^ (γ / 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (512 * C₁ / γ ^ (2 : ℕ)) * x ^ (γ / 2) := by ring
  have hxγ2_big : 512 * C₁ / γ ^ (2 : ℕ) + 2 ≤ x ^ (γ / 2) := by
    have h1 : (512 * C₁ / γ ^ (2 : ℕ) + 2) ^ (2 / γ) ≤ x := (le_max_right _ _).trans hx_ge
    have hexp1 : (2 / γ) * (γ / 2) = 1 := by field_simp [hγ.ne']
    calc 512 * C₁ / γ ^ (2 : ℕ) + 2
        = ((512 * C₁ / γ ^ (2 : ℕ) + 2) ^ (2 / γ)) ^ (γ / 2) := by
          rw [← Real.rpow_mul (by positivity), hexp1, Real.rpow_one]
      _ ≤ x ^ (γ / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hxγ_split : x ^ γ = x ^ (γ / 2) * x ^ (γ / 2) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  have hpos_γ2 : 0 < x ^ (γ / 2) := Real.rpow_pos_of_pos hx_pos _
  nlinarith

/-- **Nicolas (1971), Proposition 5 (Asymptotic `nhdsWithin 0 (Ioi 0)` Form):** -/
theorem nicolas_prop_5_of_shortInterval (h_short : ShortIntervalPrimeHypothesis) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ A : ℕ, IsHighlyComposite A →
        superiorHCN ε ≤ A →
        A ≤ superiorHCN ε * nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊ →
        ∀ p : ℕ, p.Prime →
          |(A.factorization p : ℤ) - (optExp ε p : ℤ)| ≤ 1 := by
  obtain ⟨γ, C₁, hγ_pos, hC₁_pos, hthm1⟩ := nicolas_theorem_1_of_shortInterval h_short
  let X₅ : ℝ := max 16 ((512 * C₁ / γ ^ (2 : ℕ) + 2) ^ (2 / γ))
  have hX₅_gt1 : 1 < X₅ := by
    have : (16 : ℝ) ≤ X₅ := le_max_left _ _
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ε₅ : ℝ := Real.log 2 / Real.log X₅
  have hε₅_pos : 0 < ε₅ := div_pos hlog2 (Real.log_pos hX₅_gt1)
  have hev_lt : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < ε₅ :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε₅_pos)
  filter_upwards [hthm1, hev_lt, self_mem_nhdsWithin] with ε hben_all hε_lt hε A hA hNA hANP p hp
  have hx_pos : 0 < (2 : ℝ) ^ (1 / ε) := Real.rpow_pos_of_pos two_pos _
  have hX₅_le : X₅ ≤ (2 : ℝ) ^ (1 / ε) := by
    have hlogX_pos : 0 < Real.log X₅ := Real.log_pos hX₅_gt1
    have h1 : Real.log X₅ ≤ (1 / ε) * Real.log 2 := by
      have := (le_div_iff₀ hlogX_pos).mp hε_lt.le
      rw [one_div_mul_eq_div, le_div_iff₀ hε]
      linarith
    have hlogx : Real.log ((2 : ℝ) ^ (1 / ε)) = (1 / ε) * Real.log 2 := Real.log_rpow two_pos _
    rw [← Real.exp_log (zero_lt_one.trans hX₅_gt1), ← Real.exp_log hx_pos]
    exact Real.exp_le_exp.mpr (h1.trans_eq hlogx.symm)
  obtain ⟨h1, h2, _⟩ :=
    nicolas_prop_5_of_benefit_bound hγ_pos hC₁_pos hε hX₅_le (hben_all A hA hNA hANP) hp
  rw [abs_le]
  omega

/-- **Nicolas (1971), Proposition 6 (Hatched-Zone `< 1` Width Above Constant Layer `k'`):**
For `k > max 2 (⌊2 / (γ * log 2)⌋₊ + 1)`, the transition scale `x_k = layerScale ε k` satisfies
`x_k ≤ x ^ (γ / 2)`, so the hatched zone around `x_k` has width `< 1 / 2` on each side and
`expLevelCard A k` can differ from `(Nat.primesLE ⌊x_k⌋₊).card` by at most `1`. -/
theorem nicolas_prop_6_hatched_zone {γ C₁ : ℝ} (hγ : 0 < γ) (hC₁ : 0 < C₁)
    {ε : ℝ} (hε : 0 < ε) {A : ℕ} (hA : IsHighlyComposite A)
    (hx_ge :
      max (max 16 ((512 * C₁ / γ ^ (2 : ℕ) + 2) ^ (2 / γ)))
        ((16 * C₁ / (γ * Real.log 2) + 2) ^ (4 / γ)) ≤ (2 : ℝ) ^ (1 / ε))
    (hben : benefit ε A ≤ C₁ * ((2 : ℝ) ^ (1 / ε)) ^ (-γ))
    {k : ℕ} (hk : max 2 (⌊2 / (γ * Real.log 2)⌋₊ + 1) < k) :
    let c_opt := (Nat.primesLE ⌊layerScale ε k⌋₊).card
    expLevelCard A k ∈ Finset.Icc (c_opt - 1) (c_opt + 1) := by
  intro c_opt
  set x : ℝ := (2 : ℝ) ^ (1 / ε)
  set x_k : ℝ := layerScale ε k
  have hk1 : 1 ≤ k := by omega
  have hxk_pos : 0 < x_k := layerScale_pos hk1
  have hx16 : (16 : ℝ) ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx_ge
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_eq : Real.log x = (1 / ε) * Real.log 2 := Real.log_rpow two_pos _
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hε_eq : ε = Real.log 2 / Real.log x := by
    rw [hlogx_eq]; field_simp [hε.ne', hlog2_pos.ne']
  -- Step 1: `x_k ≤ x ^ (γ / 2)` for `k > ⌊2 / (γ * log 2)⌋₊ + 1`
  have hxk_le_xγ2 : x_k ≤ x ^ (γ / 2) := by
    have hk_gt_fl : ⌊2 / (γ * Real.log 2)⌋₊ + 1 < k := (le_max_right _ _).trans_lt hk
    have hk_gt : 2 / (γ * Real.log 2) < (k : ℝ) := by
      have h1 := Nat.lt_floor_add_one (2 / (γ * Real.log 2))
      have h2 : (⌊2 / (γ * Real.log 2)⌋₊ : ℝ) + 1 < (k : ℝ) := by exact_mod_cast hk_gt_fl
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hinv_lt : 1 / (k : ℝ) < (γ / 2) * Real.log 2 := by
      rw [div_lt_iff₀ hk_pos]
      have := (div_lt_iff₀ (mul_pos hγ hlog2_pos)).mp hk_gt
      linarith
    have hlog_frac : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ (γ / 2) * Real.log 2 := by
      have hfrac : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by field_simp [hk_pos.ne']
      rw [hfrac]
      have h1 : Real.log (1 + 1 / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (k : ℝ))]
      exact h1.trans hinv_lt.le
    have hlog_xk : Real.log x_k ≤ Real.log (x ^ (γ / 2)) := by
      have h1 : Real.log x_k = (1 / ε) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        dsimp [x_k, layerScale]
        exact Real.log_rpow (by positivity) _
      rw [h1, Real.log_rpow hx_pos, hlogx_eq]
      calc (1 / ε) * Real.log (((k : ℝ) + 1) / (k : ℝ))
          ≤ (1 / ε) * ((γ / 2) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog_frac (by positivity)
        _ = γ / 2 * (1 / ε * Real.log 2) := by ring
    rw [← Real.exp_log hxk_pos, ← Real.exp_log (Real.rpow_pos_of_pos hx_pos _)]
    exact Real.exp_le_exp.mpr hlog_xk
  -- Step 2: `2 * δ_x * x ^ (γ / 2) < 1 / 2` (which also implies `δ_x < 1 / 4 ≤ 1 / 2`)
  set δ_x : ℝ := (C₁ / Real.log 2) * Real.log x * x ^ (-γ)
  have hδ_nn : 0 ≤ δ_x := by dsimp [δ_x]; positivity
  have h2δ_lt_half : 2 * δ_x * x ^ (γ / 2) < 1 / 2 := by
    have hlog_rpow : Real.log x ≤ (4 / γ) * x ^ (γ / 4) := by
      have h := Real.log_le_rpow_div hx_pos.le (ε := γ / 4) (by positivity)
      have : x ^ (γ / 4) / (γ / 4) = (4 / γ) * x ^ (γ / 4) := by field_simp [hγ.ne']
      rwa [this] at h
    have hlhs_le :
        2 * δ_x * x ^ (γ / 2) ≤ (8 * C₁ / (γ * Real.log 2)) * x ^ (-(γ / 4)) := by
      dsimp [δ_x]
      have hrpow_prod : x ^ (-γ) * x ^ (γ / 2) * x ^ (γ / 4) = x ^ (-(γ / 4)) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        congr 1; ring
      calc 2 * (C₁ / Real.log 2 * Real.log x * x ^ (-γ)) * x ^ (γ / 2)
          = (2 * C₁ / Real.log 2) * Real.log x * (x ^ (-γ) * x ^ (γ / 2)) := by ring
        _ ≤ (2 * C₁ / Real.log 2) * ((4 / γ) * x ^ (γ / 4)) * (x ^ (-γ) * x ^ (γ / 2)) := by
            gcongr
        _ = (8 * C₁ / (γ * Real.log 2)) * (x ^ (-γ) * x ^ (γ / 2) * x ^ (γ / 4)) := by ring
        _ = (8 * C₁ / (γ * Real.log 2)) * x ^ (-(γ / 4)) := by rw [hrpow_prod]
    have hxγ4_big : 16 * C₁ / (γ * Real.log 2) + 2 ≤ x ^ (γ / 4) := by
      have h1 : (16 * C₁ / (γ * Real.log 2) + 2) ^ (4 / γ) ≤ x :=
        (le_max_right _ _).trans hx_ge
      have hexp1 : (4 / γ) * (γ / 4) = 1 := by field_simp [hγ.ne']
      calc 16 * C₁ / (γ * Real.log 2) + 2
          = ((16 * C₁ / (γ * Real.log 2) + 2) ^ (4 / γ)) ^ (γ / 4) := by
            rw [← Real.rpow_mul (by positivity), hexp1, Real.rpow_one]
        _ ≤ x ^ (γ / 4) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have hrhs_lt : (8 * C₁ / (γ * Real.log 2)) * x ^ (-(γ / 4)) < 1 / 2 := by
      rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv,
        div_lt_div_iff₀ (Real.rpow_pos_of_pos hx_pos _) two_pos]
      have hrew16 : (8 * C₁ / (γ * Real.log 2)) * 2 = 16 * C₁ / (γ * Real.log 2) := by ring
      linarith
    exact hlhs_le.trans_lt hrhs_lt
  have hδ_le_half : δ_x ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ x ^ (γ / 2) := Real.one_le_rpow (by linarith) (by positivity)
    nlinarith
  -- Step 3: Compare `U = expLevelSet A k` and `V = Nat.primesLE ⌊x_k⌋₊`
  set U := expLevelSet A k
  set V := Nat.primesLE ⌊x_k⌋₊
  have hU_pref : IsPrimePrefix U := isPrimePrefix_expLevelSet hA hk1
  have hV_pref : IsPrimePrefix V := isPrimePrefix_primesLE ⌊x_k⌋₊
  rw [Finset.mem_Icc]
  change V.card - 1 ≤ U.card ∧ U.card ≤ V.card + 1
  constructor
  · -- Prove `c_opt - 1 ≤ U.card` (i.e. `¬ (U.card + 2 ≤ V.card)`)
    suffices h : ¬ (U.card + 2 ≤ V.card) by omega
    intro hge
    have hsub : U ⊆ V := isPrimePrefix_subset_of_card_le hU_pref hV_pref (by omega)
    have hcard_sdiff : 1 < (V \ U).card := by
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hcard_sdiff
    have hmem_bound : ∀ p ∈ V \ U, x_k - 1 / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x_k := by
      intro p hp_mem
      obtain ⟨hpV, hp_notU⟩ := Finset.mem_sdiff.mp hp_mem
      obtain ⟨hp_fl, hp_prime⟩ := Nat.mem_primesLE.mp hpV
      have hp_le_xk : (p : ℝ) ≤ x_k := (Nat.le_floor_iff hxk_pos.le).mp hp_fl
      have hk_le_opt : k ≤ optExp ε p :=
        (le_optExp_iff_le_layerScale hε hp_prime.two_le hk1).mpr hp_le_xk
      have hfac_lt_k : A.factorization p < k := by
        by_contra! hge_fac
        exact hp_notU ((mem_expLevelSet_iff hA.ne_zero hk1).mpr ⟨hp_prime, hge_fac⟩)
      have hle1 : localGain ε p k ≤ localGain ε p (optExp ε p) :=
        localGain_le_of_le_optExp hε hp_prime.two_le hk_le_opt le_rfl
      have hle2 : localGain ε p (A.factorization p) ≤ localGain ε p (k - 1) :=
        localGain_le_of_le_optExp hε hp_prime.two_le (by omega) (by omega)
      have hsingle :
          localGain ε p (optExp ε p) - localGain ε p (A.factorization p) ≤ benefit ε A := by
        have h := sum_prime_deficits_le_benefit hε A (T := {p})
          (fun q hq => (Finset.mem_singleton.mp hq) ▸ hp_prime)
        simpa using h
      have hstep :
          localGain ε p k - localGain ε p (k - 1) = ε * (Real.log x_k - Real.log (p : ℝ)) := by
        have hs := localGain_succ_sub ε p (k - 1)
        rw [show (k - 1) + 1 = k by omega] at hs
        have hc1 : ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 := by
          rw [Nat.cast_sub hk1]; push_cast; ring
        have hc2 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub hk1]; push_cast; ring
        rw [hc1, hc2, ← mul_log_layerScale hε hk1] at hs
        dsimp [x_k]; linarith
      have hmul_le : ε * (Real.log x_k - Real.log (p : ℝ)) ≤ C₁ * x ^ (-γ) := by
        linarith [hle1, hle2, hsingle, hben, hstep]
      have hlog_le : Real.log x_k - Real.log (p : ℝ) ≤ δ_x := by
        rw [hε_eq, div_mul_eq_mul_div, div_le_iff₀ hlogx_pos] at hmul_le
        have hdiv := (le_div_iff₀ hlog2_pos).mpr (show (Real.log x_k - Real.log (p : ℝ)) * Real.log 2 ≤
          C₁ * x ^ (-γ) * Real.log x by linarith)
        convert hdiv using 1
        dsimp [δ_x]; ring
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hlin : (x_k - (p : ℝ)) / x_k ≤ Real.log x_k - Real.log (p : ℝ) := by
        have h1 : Real.log ((p : ℝ) / x_k) ≤ (p : ℝ) / x_k - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hp_pos hxk_pos)
        rw [Real.log_div hp_pos.ne' hxk_pos.ne'] at h1
        have : 1 - (p : ℝ) / x_k = (x_k - (p : ℝ)) / x_k := by field_simp [hxk_pos.ne']
        linarith
      have hgap : x_k - (p : ℝ) ≤ δ_x * x_k :=
        (div_le_iff₀ hxk_pos).mp (hlin.trans hlog_le)
      have hδxk_lt : δ_x * x_k < 1 / 2 := by
        have h1 : δ_x * x_k ≤ δ_x * x ^ (γ / 2) := mul_le_mul_of_nonneg_left hxk_le_xγ2 hδ_nn
        have h2 : 0 ≤ δ_x * x ^ (γ / 2) := by positivity
        linarith
      exact ⟨by linarith, hp_le_xk⟩
    obtain ⟨h1_low, h1_high⟩ := hmem_bound p₁ hp₁
    obtain ⟨h2_low, h2_high⟩ := hmem_bound p₂ hp₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (p₁ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
    · have : (p₂ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      linarith
  · -- Prove `U.card ≤ c_opt + 1` (i.e. `¬ (V.card + 2 ≤ U.card)`)
    suffices h : ¬ (V.card + 2 ≤ U.card) by omega
    intro hge
    have hsub : V ⊆ U := isPrimePrefix_subset_of_card_le hV_pref hU_pref (by omega)
    have hcard_sdiff : 1 < (U \ V).card := by
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hcard_sdiff
    have hmem_bound : ∀ p ∈ U \ V, x_k < (p : ℝ) ∧ (p : ℝ) < x_k + 1 / 2 := by
      intro p hp_mem
      obtain ⟨hpU, hp_notV⟩ := Finset.mem_sdiff.mp hp_mem
      obtain ⟨hp_prime, hk_le_fac⟩ := (mem_expLevelSet_iff hA.ne_zero hk1).mp hpU
      have hp_gt_xk : x_k < (p : ℝ) := by
        by_contra! hle
        exact hp_notV (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hxk_pos.le).mpr hle, hp_prime⟩)
      have hopt_lt_k : optExp ε p < k := by
        by_contra! hge_opt
        have := (le_optExp_iff_le_layerScale hε hp_prime.two_le hk1).mp hge_opt
        linarith
      have hle1 : localGain ε p (k - 1) ≤ localGain ε p (optExp ε p) :=
        localGain_le_optExp hε hp_prime.two_le (k - 1)
      have hle2 : localGain ε p (A.factorization p) ≤ localGain ε p k := by
        rcases eq_or_lt_of_le hk_le_fac with heq | hlt
        · rw [heq]
        · exact (localGain_lt_of_optExp_le hε hp_prime.two_le (by omega) hlt).le
      have hsingle :
          localGain ε p (optExp ε p) - localGain ε p (A.factorization p) ≤ benefit ε A := by
        have h := sum_prime_deficits_le_benefit hε A (T := {p})
          (fun q hq => (Finset.mem_singleton.mp hq) ▸ hp_prime)
        simpa using h
      have hstep :
          localGain ε p (k - 1) - localGain ε p k = ε * (Real.log (p : ℝ) - Real.log x_k) := by
        have hs := localGain_succ_sub ε p (k - 1)
        rw [show (k - 1) + 1 = k by omega] at hs
        have hc1 : ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 := by
          rw [Nat.cast_sub hk1]; push_cast; ring
        have hc2 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub hk1]; push_cast; ring
        rw [hc1, hc2, ← mul_log_layerScale hε hk1] at hs
        dsimp [x_k]; linarith
      have hmul_le : ε * (Real.log (p : ℝ) - Real.log x_k) ≤ C₁ * x ^ (-γ) := by
        linarith [hle1, hle2, hsingle, hben, hstep]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hlog_le : Real.log ((p : ℝ) / x_k) ≤ δ_x := by
        rw [Real.log_div hp_pos.ne' hxk_pos.ne']
        rw [hε_eq, div_mul_eq_mul_div, div_le_iff₀ hlogx_pos] at hmul_le
        have hdiv := (le_div_iff₀ hlog2_pos).mpr (show (Real.log (p : ℝ) - Real.log x_k) * Real.log 2 ≤
          C₁ * x ^ (-γ) * Real.log x by linarith)
        convert hdiv using 1
        dsimp [δ_x]; ring
      have hquot_le : (p : ℝ) / x_k ≤ 1 + 2 * δ_x := by
        rw [← Real.exp_log (div_pos hp_pos hxk_pos)]
        exact (Real.exp_le_exp.mpr hlog_le).trans (exp_le_one_add_two_mul_local hδ_nn hδ_le_half)
      have hp_le_add : (p : ℝ) ≤ x_k + 2 * δ_x * x_k := by
        have := (div_le_iff₀ hxk_pos).mp hquot_le
        linarith
      have h2δxk_lt : 2 * δ_x * x_k < 1 / 2 :=
        (mul_le_mul_of_nonneg_left hxk_le_xγ2 (by positivity)).trans_lt h2δ_lt_half
      exact ⟨hp_gt_xk, by linarith⟩
    obtain ⟨h1_low, h1_high⟩ := hmem_bound p₁ hp₁
    obtain ⟨h2_low, h2_high⟩ := hmem_bound p₂ hp₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (p₁ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
    · have : (p₂ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      linarith

private theorem isHighlyComposite_eq_of_expLevelCard_eq {A A' K : ℕ}
    (hA : IsHighlyComposite A) (hA' : IsHighlyComposite A')
    (hbA : ∀ p : ℕ, p.Prime → A.factorization p ≤ K)
    (hbA' : ∀ p : ℕ, p.Prime → A'.factorization p ≤ K)
    (heq_card : ∀ k ∈ Finset.Icc 1 K, expLevelCard A k = expLevelCard A' k) :
    A = A' := by
  refine Nat.factorization_inj hA.ne_zero hA'.ne_zero ?_
  ext p
  by_cases hp : p.Prime
  · apply le_antisymm
    · rcases eq_or_ne (A.factorization p) 0 with h0 | hne0
      · omega
      · set k := A.factorization p
        have hkI : k ∈ Finset.Icc 1 K :=
          Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne0, hbA p hp⟩
        have hset_eq : expLevelSet A k = expLevelSet A' k :=
          isPrimePrefix_eq_of_card_eq
            (isPrimePrefix_expLevelSet hA (Finset.mem_Icc.mp hkI).1)
            (isPrimePrefix_expLevelSet hA' (Finset.mem_Icc.mp hkI).1)
            (heq_card k hkI)
        have hmem : p ∈ expLevelSet A' k := by
          rw [← hset_eq, mem_expLevelSet_iff hA.ne_zero (Finset.mem_Icc.mp hkI).1]
          exact ⟨hp, le_rfl⟩
        exact ((mem_expLevelSet_iff hA'.ne_zero (Finset.mem_Icc.mp hkI).1).mp hmem).2
    · rcases eq_or_ne (A'.factorization p) 0 with h0 | hne0
      · omega
      · set k := A'.factorization p
        have hkI : k ∈ Finset.Icc 1 K :=
          Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne0, hbA' p hp⟩
        have hset_eq : expLevelSet A k = expLevelSet A' k :=
          isPrimePrefix_eq_of_card_eq
            (isPrimePrefix_expLevelSet hA (Finset.mem_Icc.mp hkI).1)
            (isPrimePrefix_expLevelSet hA' (Finset.mem_Icc.mp hkI).1)
            (heq_card k hkI)
        have hmem : p ∈ expLevelSet A k := by
          rw [hset_eq, mem_expLevelSet_iff hA'.ne_zero (Finset.mem_Icc.mp hkI).1]
          exact ⟨hp, le_rfl⟩
        exact ((mem_expLevelSet_iff hA.ne_zero (Finset.mem_Icc.mp hkI).1).mp hmem).2
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem sigma_zero_split_expLevelTwo {B : ℕ} (hB : B ≠ 0) :
    expLevelCard B 2 ≤ expLevelCard B 1 ∧
      σ 0 B =
        2 ^ (expLevelCard B 1 - expLevelCard B 2) *
          ∏ p ∈ expLevelSet B 2, (B.factorization p + 1) := by
  have hsub : expLevelSet B 2 ⊆ expLevelSet B 1 := by
    intro p hp
    rw [mem_expLevelSet_iff hB (by decide)] at hp
    rw [mem_expLevelSet_iff hB le_rfl]
    exact ⟨hp.1, by omega⟩
  have h1_eq : expLevelSet B 1 = B.primeFactors := by
    ext p
    simp only [expLevelSet, Finset.mem_filter, and_iff_left_iff_imp]
    intro hp
    obtain ⟨hp_p, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact (hp_p.dvd_iff_one_le_factorization hB).mp hdvd
  refine ⟨Finset.card_le_card hsub, ?_⟩
  rw [sigma_zero_eq_prod_factorization hB, ← h1_eq,
    ← Finset.prod_sdiff hsub]
  have hones :
      ∏ p ∈ expLevelSet B 1 \ expLevelSet B 2, (B.factorization p + 1) =
        2 ^ (expLevelCard B 1 - expLevelCard B 2) := by
    calc ∏ p ∈ expLevelSet B 1 \ expLevelSet B 2, (B.factorization p + 1)
        = ∏ _p ∈ expLevelSet B 1 \ expLevelSet B 2, 2 := by
          refine Finset.prod_congr rfl fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
          obtain ⟨hp_p, hge1⟩ := (mem_expLevelSet_iff hB le_rfl).mp hp1
          have hlt2 : B.factorization p < 2 := by
            by_contra! hge2
            exact hp2 ((mem_expLevelSet_iff hB (by decide)).mpr ⟨hp_p, hge2⟩)
          omega
      _ = 2 ^ (expLevelSet B 1 \ expLevelSet B 2).card := Finset.prod_const 2
      _ = 2 ^ (expLevelCard B 1 - expLevelCard B 2) := by
          rw [Finset.card_sdiff_of_subset hsub]; rfl
  rw [hones]

private theorem expLevelOne_le_add_two_of_higher_eq {A A' K D₀ : ℕ}
    (hD₀ : 1 ≤ D₀)
    (hA : IsHighlyComposite A) (hA' : IsHighlyComposite A')
    (hbA : ∀ p : ℕ, p.Prime → A.factorization p ≤ K)
    (hbA' : ∀ p : ℕ, p.Prime → A'.factorization p ≤ K)
    (hσA : D₀ ≤ σ 0 A) (hσA' : σ 0 A' ≤ 4 * D₀)
    (heq_higher : ∀ k ∈ Finset.Icc 2 K, expLevelCard A k = expLevelCard A' k) :
    expLevelCard A' 1 ≤ expLevelCard A 1 + 2 := by
  obtain ⟨hc2_le_A, hsplitA⟩ := sigma_zero_split_expLevelTwo hA.ne_zero
  obtain ⟨hc2_le_A', hsplitA'⟩ := sigma_zero_split_expLevelTwo hA'.ne_zero
  -- Check whether `expLevelSet A 2` is empty or `2 ≤ K`
  have hset2_eq : expLevelSet A 2 = expLevelSet A' 2 := by
    rcases lt_or_ge K 2 with hK2 | hK2
    · have hemptyA : expLevelSet A 2 = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp
        obtain ⟨hp_p, hge2⟩ := (mem_expLevelSet_iff hA.ne_zero (by decide)).mp hp
        have := hbA p hp_p
        omega
      have hemptyA' : expLevelSet A' 2 = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp
        obtain ⟨hp_p, hge2⟩ := (mem_expLevelSet_iff hA'.ne_zero (by decide)).mp hp
        have := hbA' p hp_p
        omega
      rw [hemptyA, hemptyA']
    · exact isPrimePrefix_eq_of_card_eq
        (isPrimePrefix_expLevelSet hA (by decide))
        (isPrimePrefix_expLevelSet hA' (by decide))
        (heq_higher 2 (Finset.mem_Icc.mpr ⟨le_rfl, hK2⟩))
  have hc2_eq : expLevelCard A 2 = expLevelCard A' 2 := by
    unfold expLevelCard; rw [hset2_eq]
  have hprod_eq :
      ∏ p ∈ expLevelSet A 2, (A.factorization p + 1) =
        ∏ p ∈ expLevelSet A' 2, (A'.factorization p + 1) := by
    rw [← hset2_eq]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hp_p, hge2⟩ := (mem_expLevelSet_iff hA.ne_zero (by decide)).mp hp
    have hpA' : p ∈ expLevelSet A' 2 := hset2_eq ▸ hp
    have hge2' : 2 ≤ A'.factorization p :=
      ((mem_expLevelSet_iff hA'.ne_zero (by decide)).mp hpA').2
    have hle1 : A.factorization p ≤ A'.factorization p := by
      set k := A.factorization p
      have hkI : k ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨hge2, hbA p hp_p⟩
      have hsk : expLevelSet A k = expLevelSet A' k :=
        isPrimePrefix_eq_of_card_eq
          (isPrimePrefix_expLevelSet hA (by omega))
          (isPrimePrefix_expLevelSet hA' (by omega))
          (heq_higher k hkI)
      have hm : p ∈ expLevelSet A' k := by
        rw [← hsk, mem_expLevelSet_iff hA.ne_zero (by omega)]
        exact ⟨hp_p, le_rfl⟩
      exact ((mem_expLevelSet_iff hA'.ne_zero (by omega)).mp hm).2
    have hle2 : A'.factorization p ≤ A.factorization p := by
      set k := A'.factorization p
      have hkI : k ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨hge2', hbA' p hp_p⟩
      have hsk : expLevelSet A k = expLevelSet A' k :=
        isPrimePrefix_eq_of_card_eq
          (isPrimePrefix_expLevelSet hA (by omega))
          (isPrimePrefix_expLevelSet hA' (by omega))
          (heq_higher k hkI)
      have hm : p ∈ expLevelSet A k := by
        rw [hsk, mem_expLevelSet_iff hA'.ne_zero (by omega)]
        exact ⟨hp_p, le_rfl⟩
      exact ((mem_expLevelSet_iff hA.ne_zero (by omega)).mp hm).2
    omega
  by_contra! hgt3
  have hexp_ge : (expLevelCard A 1 - expLevelCard A 2) + 3 ≤
      expLevelCard A' 1 - expLevelCard A' 2 := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hexp_ge
  have hσ_eight : 8 * σ 0 A ≤ σ 0 A' := by
    rw [hsplitA', ← hprod_eq, hd, pow_add, pow_add, hsplitA]
    have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 two_pos
    calc 8 * (2 ^ (expLevelCard A 1 - expLevelCard A 2) *
            ∏ p ∈ expLevelSet A 2, (A.factorization p + 1))
        = (2 ^ (expLevelCard A 1 - expLevelCard A 2) * 2 ^ 3 * 1) *
            ∏ p ∈ expLevelSet A 2, (A.factorization p + 1) := by ring
      _ ≤ (2 ^ (expLevelCard A 1 - expLevelCard A 2) * 2 ^ 3 * 2 ^ d) *
            ∏ p ∈ expLevelSet A 2, (A.factorization p + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2d_pos)
  omega

/-- **Generalized Nicolas (1971) Théorème 3 (Divisor-Band Profile Count Bound):**
Assuming `ShortIntervalPrimeHypothesis`, there exist absolute constants `C_band > 0` and
`X_band ≥ 6000000` such that for every `0 < ε` with `X_band ≤ (2 : ℝ) ^ (1 / ε)` and every
zero-benefit tie-variant `N_star` (`IsZeroBenefit ε N_star`), every finite set `F` of highly
composite numbers satisfying `σ 0 N_star ≤ σ 0 A ≤ 4 * σ 0 N_star` has cardinality
`(F.card : ℝ) ≤ ((2 : ℝ) ^ (1 / ε)) ^ C_band`. -/
theorem zeroBenefit_band_count_bound (h_short : ShortIntervalPrimeHypothesis) :
    ∃ (C_band X_band : ℝ),
      0 < C_band ∧ 6000000 ≤ X_band ∧
      ∀ {ε : ℝ}, 0 < ε →
        X_band ≤ (2 : ℝ) ^ (1 / ε) →
        ∀ {N_star : ℕ},
          IsZeroBenefit ε N_star →
          ∀ (F : Finset ℕ),
            (∀ A ∈ F, IsHighlyComposite A ∧ σ 0 N_star ≤ σ 0 A ∧ σ 0 A ≤ 4 * σ 0 N_star) →
            (F.card : ℝ) ≤ ((2 : ℝ) ^ (1 / ε)) ^ C_band := by
  classical
  obtain ⟨γ, C₁, X₁, hγ_pos, hC₁_pos, hX₁_6M, hben_band⟩ := zeroBenefit_band_benefit_bound h_short
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k' : ℕ := max 2 (⌊2 / (γ * Real.log 2)⌋₊ + 1)
  let C_band : ℝ := (k' : ℝ) + 4 * Real.log 3 + 1
  have hC_band_pos : 0 < C_band := by
    dsimp [C_band]
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  let X_band : ℝ :=
    max X₁
      (max ((512 * C₁ / γ ^ (2 : ℕ) + 2) ^ (2 / γ))
        (max ((16 * C₁ / (γ * Real.log 2) + 2) ^ (4 / γ))
          (3 * (2 : ℝ) ^ k')))
  refine ⟨C_band, X_band, hC_band_pos, hX₁_6M.trans (le_max_left _ _), ?_⟩
  intro ε hε hx_ge N_star hN_zero F hF
  set x : ℝ := (2 : ℝ) ^ (1 / ε)
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx_ge
  have hx_6M : 6000000 ≤ x := hX₁_6M.trans hx1
  have hx_pos : 0 < x := by linarith
  have hx_prop5 : max 16 ((512 * C₁ / γ ^ (2 : ℕ) + 2) ^ (2 / γ)) ≤ x :=
    max_le (by linarith) (((le_max_left _ _).trans (le_max_right _ _)).trans hx_ge)
  have hx_prop6 :
      max (max 16 ((512 * C₁ / γ ^ (2 : ℕ) + 2) ^ (2 / γ)))
        ((16 * C₁ / (γ * Real.log 2) + 2) ^ (4 / γ)) ≤ x :=
    max_le hx_prop5
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx_ge)
  have hx_3pow : 3 * (2 : ℝ) ^ k' ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx_ge
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ x := by norm_num; linarith
    have h := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at h; push_cast at h
    have hlog2_gt : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    linarith
  let k'' : ℕ := ⌊4 * Real.log x⌋₊
  -- Every `A ∈ F` has `A.factorization p ≤ k''` for all primes `p`
  have hA_ben : ∀ A ∈ F, benefit ε A ≤ C₁ * x ^ (-γ) := fun A hAF =>
    hben_band hε hx1 hN_zero (hF A hAF).1 (hF A hAF).2.1 (hF A hAF).2.2
  have hA_fac_le : ∀ A ∈ F, ∀ p : ℕ, p.Prime → A.factorization p ≤ k'' := by
    intro A hAF p hp
    obtain ⟨h1, _, hopt3⟩ :=
      nicolas_prop_5_of_benefit_bound hγ_pos hC₁_pos hε hx_prop5 (hA_ben A hAF) hp
    have hreal : (A.factorization p : ℝ) ≤ 4 * Real.log x := by
      have hcast : (A.factorization p : ℝ) ≤ (optExp ε p : ℝ) + 1 := by exact_mod_cast h1
      linarith
    exact (Nat.le_floor_iff (by positivity)).mpr hreal
  -- Map `A ∈ F` to its higher-level profile `g A : ∀ k ∈ Icc 2 k'', ℕ`
  let S_idx : Finset ℕ := Finset.Icc 2 k''
  let g : ℕ → (∀ k ∈ S_idx, ℕ) := fun A k _ => expLevelCard A k
  let box : ℕ → Finset ℕ := fun k =>
    if k ≤ k' then Finset.Icc 0 ⌊x⌋₊
    else Finset.Icc ((Nat.primesLE ⌊layerScale ε k⌋₊).card - 1)
      ((Nat.primesLE ⌊layerScale ε k⌋₊).card + 1)
  -- Step 1: `F.image g ⊆ S_idx.pi box`
  have himg_sub : F.image g ⊆ S_idx.pi box := by
    intro y hy
    obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_pi]
    intro k hkS
    dsimp [g, box]
    split_ifs with hkk'
    · rw [Finset.mem_Icc]
      refine ⟨Nat.zero_le _, ?_⟩
      have hsub_fl : expLevelSet A k ⊆ Finset.Icc 1 ⌊x⌋₊ := by
        intro p hp
        obtain ⟨hp_p, hk_fac⟩ :=
          (mem_expLevelSet_iff (hF A hAF).1.ne_zero (by linarith [(Finset.mem_Icc.mp hkS).1])).mp hp
        have h2_fac : 2 ≤ A.factorization p := (Finset.mem_Icc.mp hkS).1.trans hk_fac
        obtain ⟨h1, _, _⟩ :=
          nicolas_prop_5_of_benefit_bound hγ_pos hC₁_pos hε hx_prop5 (hA_ben A hAF) hp_p
        have hopt_pos : 0 < optExp ε p := by omega
        exact Finset.mem_Icc.mpr ⟨hp_p.one_le, le_cutoff_of_optExp_pos hε hopt_pos⟩
      calc expLevelCard A k ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_le_card hsub_fl
        _ = ⌊x⌋₊ := by simp
    · exact nicolas_prop_6_hatched_zone hγ_pos hC₁_pos hε (hF A hAF).1 hx_prop6
        (hA_ben A hAF) (Nat.lt_of_not_ge hkk')
  -- Step 2: Each fiber `F.filter (fun A => g A = y)` has size `≤ 3`
  have hfiber_le3 : ∀ y ∈ F.image g, (F.filter (fun A => g A = y)).card ≤ 3 := by
    intro y hy
    set fib := F.filter (fun A => g A = y)
    obtain ⟨A_w, hAwF, hAw_eq⟩ := Finset.mem_image.mp hy
    have hfib_ne : fib.Nonempty := ⟨A_w, Finset.mem_filter.mpr ⟨hAwF, hAw_eq⟩⟩
    let c_min : ℕ := (fib.image (fun A => expLevelCard A 1)).min' (hfib_ne.image _)
    have hc_min_mem : c_min ∈ fib.image (fun A => expLevelCard A 1) :=
      Finset.min'_mem _ (hfib_ne.image _)
    obtain ⟨A₀, hA₀_fib, hA₀_c1⟩ := Finset.mem_image.mp hc_min_mem
    have hA₀_F : A₀ ∈ F := (Finset.mem_filter.mp hA₀_fib).1
    have hA₀_g : g A₀ = y := (Finset.mem_filter.mp hA₀_fib).2
    have hmaps : Set.MapsTo (fun A => expLevelCard A 1) (↑fib) (↑(Finset.Icc c_min (c_min + 2))) := by
      intro A hA_fib
      rw [Finset.mem_coe] at hA_fib ⊢
      have hAF : A ∈ F := (Finset.mem_filter.mp hA_fib).1
      have hAg : g A = y := (Finset.mem_filter.mp hA_fib).2
      have hmin_le : c_min ≤ expLevelCard A 1 :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨A, hA_fib, rfl⟩)
      have hhigher_eq : ∀ k ∈ Finset.Icc 2 k'', expLevelCard A₀ k = expLevelCard A k := by
        intro k hk
        have := congrFun (congrFun (hA₀_g.trans hAg.symm) k) hk
        exact this
      have hle_add2 :=
        expLevelOne_le_add_two_of_higher_eq (sigma_zero_pos hN_zero.1)
          (hF A₀ hA₀_F).1 (hF A hAF).1 (hA_fac_le A₀ hA₀_F) (hA_fac_le A hAF)
          (hF A₀ hA₀_F).2.1 (hF A hAF).2.2 hhigher_eq
      rw [hA₀_c1] at hle_add2
      exact Finset.mem_Icc.mpr ⟨hmin_le, hle_add2⟩
    have hinj : Set.InjOn (fun A => expLevelCard A 1) (↑fib) := by
      intro A₁ hA₁ A₂ hA₂ hc1_eq
      rw [Finset.mem_coe] at hA₁ hA₂
      have hA₁F : A₁ ∈ F := (Finset.mem_filter.mp hA₁).1
      have hA₂F : A₂ ∈ F := (Finset.mem_filter.mp hA₂).1
      have hg12 : g A₁ = g A₂ := (Finset.mem_filter.mp hA₁).2.trans (Finset.mem_filter.mp hA₂).2.symm
      refine isHighlyComposite_eq_of_expLevelCard_eq (hF A₁ hA₁F).1 (hF A₂ hA₂F).1
        (hA_fac_le A₁ hA₁F) (hA_fac_le A₂ hA₂F) ?_
      intro k hk
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with heq1 | hgt1
      · rw [← heq1]; exact hc1_eq
      · have hk2 : k ∈ S_idx := Finset.mem_Icc.mpr ⟨hgt1, (Finset.mem_Icc.mp hk).2⟩
        exact congrFun (congrFun hg12 k) hk2
    calc fib.card ≤ (Finset.Icc c_min (c_min + 2)).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = 3 := by simp; omega
  have hF_le_pi : F.card ≤ 3 * (S_idx.pi box).card := by
    calc F.card = ∑ y ∈ F.image g, (F.filter (fun A => g A = y)).card :=
          Finset.card_eq_sum_card_image g F
      _ ≤ ∑ _y ∈ F.image g, 3 := Finset.sum_le_sum hfiber_le3
      _ = 3 * (F.image g).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * (S_idx.pi box).card := Nat.mul_le_mul_left 3 (Finset.card_le_card himg_sub)
  -- Step 3: Bound `((S_idx.pi box).card : ℝ)` by `(2 * x) ^ k' * 3 ^ k''`
  have hpi_real :
      ((S_idx.pi box).card : ℝ) ≤ (2 * x) ^ k' * (3 : ℝ) ^ k'' := by
    rw [Finset.card_pi, Nat.cast_prod]
    have hpt : ∀ k ∈ S_idx, ((box k).card : ℝ) ≤ if k ≤ k' then 2 * x else 3 := by
      intro k _
      dsimp [box]
      split_ifs with hkk'
      · simp only [Nat.card_Icc, Nat.sub_zero]
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
        push_cast
        linarith
      · set c := (Nat.primesLE ⌊layerScale ε k⌋₊).card
        have hle3 : (Finset.Icc (c - 1) (c + 1)).card ≤ 3 := by
          rw [Nat.card_Icc]; omega
        exact_mod_cast hle3
    calc ∏ k ∈ S_idx, ((box k).card : ℝ)
        ≤ ∏ k ∈ S_idx, (if k ≤ k' then 2 * x else 3) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hpt
      _ = (∏ k ∈ S_idx.filter (· ≤ k'), (2 * x)) *
            (∏ k ∈ S_idx.filter (fun k => ¬ k ≤ k'), (3 : ℝ)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not S_idx (· ≤ k')
            (fun k => if k ≤ k' then 2 * x else 3)]
          congr 1
          · refine Finset.prod_congr rfl fun k hk => ?_
            simp [(Finset.mem_filter.mp hk).2]
          · refine Finset.prod_congr rfl fun k hk => ?_
            simp [(Finset.mem_filter.mp hk).2]
      _ ≤ (2 * x) ^ k' * (3 : ℝ) ^ k'' := by
          rw [Finset.prod_const, Finset.prod_const]
          have hc1 : (S_idx.filter (· ≤ k')).card ≤ k' := by
            calc (S_idx.filter (· ≤ k')).card ≤ (Finset.Icc 1 k').card := by
                  refine Finset.card_le_card fun k hk => ?_
                  obtain ⟨hkS, hkk'⟩ := Finset.mem_filter.mp hk
                  exact Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hkS).1], hkk'⟩
              _ = k' := by simp
          have hc2 : (S_idx.filter (fun k => ¬ k ≤ k')).card ≤ k'' := by
            calc (S_idx.filter (fun k => ¬ k ≤ k')).card ≤ (Finset.Icc 1 k'').card := by
                  refine Finset.card_le_card fun k hk => ?_
                  obtain ⟨hkS, _⟩ := Finset.mem_filter.mp hk
                  exact Finset.mem_Icc.mpr
                    ⟨by linarith [(Finset.mem_Icc.mp hkS).1], (Finset.mem_Icc.mp hkS).2⟩
              _ = k'' := by simp
          exact mul_le_mul
            (pow_le_pow_right₀ (by linarith) hc1)
            (pow_le_pow_right₀ (by norm_num) hc2)
            (by positivity) (by positivity)
  have h3_pow_k'' : (3 : ℝ) ^ k'' ≤ x ^ (4 * Real.log 3) := by
    have hk''_le : (k'' : ℝ) ≤ 4 * Real.log x := Nat.floor_le (by positivity)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 3) k''),
      Real.log_pow, Real.rpow_def_of_pos hx_pos]
    refine Real.exp_le_exp.mpr ?_
    calc (k'' : ℝ) * Real.log 3
        ≤ (4 * Real.log x) * Real.log 3 := mul_le_mul_of_nonneg_right hk''_le hlog3_pos.le
      _ = Real.log x * (4 * Real.log 3) := by ring
  calc (F.card : ℝ)
      ≤ 3 * ((S_idx.pi box).card : ℝ) := by exact_mod_cast hF_le_pi
    _ ≤ 3 * ((2 * x) ^ k' * (3 : ℝ) ^ k'') :=
        mul_le_mul_of_nonneg_left hpi_real (by norm_num)
    _ = (3 * (2 : ℝ) ^ k') * (x ^ k' * (3 : ℝ) ^ k'') := by rw [mul_pow]; ring
    _ ≤ x * (x ^ (k' : ℝ) * x ^ (4 * Real.log 3)) := by
        rw [← Real.rpow_natCast x k']
        exact mul_le_mul hx_3pow
          (mul_le_mul_of_nonneg_left h3_pow_k'' (by positivity))
          (by positivity) hx_pos.le
    _ = x ^ (1 : ℝ) * (x ^ (k' : ℝ) * x ^ (4 * Real.log 3)) := by rw [Real.rpow_one]
    _ = x ^ C_band := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        dsimp [C_band]; congr 1; ring

/-! ### 5. Nicolas (1971) Théorème 4, JSP-000315 Growth, and Negative Resolution of Erdős #381 -/

private theorem sigma_zero_le_self {n : ℕ} (hn : 1 ≤ n) : σ 0 n ≤ n := by
  rw [sigma_zero_eq_card_divisors]
  calc n.divisors.card ≤ (Finset.Icc 1 n).card := by
        refine Finset.card_le_card fun d hd => ?_
        obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
        exact Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_of_dvd hn hdvd⟩
    _ = n := by simp

/-- **Nicolas (1971), *Répartition des nombres hautement composés de Ramanujan*,
Canad. J. Math. 23, 116–130 (Théorème 4):**
Assuming `ShortIntervalPrimeHypothesis`, there exists an absolute constant `C > 0` such that
`(highlyCompositeCount x : ℝ) ≤ (Real.log x) ^ C` for all sufficiently large `x`. -/
theorem nicolas_1971_upper_bound_of_shortInterval (h_short : ShortIntervalPrimeHypothesis) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in atTop, (highlyCompositeCount x : ℝ) ≤ (Real.log x) ^ C := by
  classical
  obtain ⟨C_band, X_band, hC_band_pos, hX_band_6M, hband_count⟩ :=
    zeroBenefit_band_count_bound h_short
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hX_band_gt1 : 1 < X_band := by linarith
  let ε_thresh : ℝ := Real.log 2 / Real.log X_band
  have hε_thresh_pos : 0 < ε_thresh := div_pos hlog2_pos (Real.log_pos hX_band_gt1)
  let D_thresh : ℕ := σ 0 (superiorHCN ε_thresh)
  let D_cut : ℕ := 2 * max 2 D_thresh
  let C : ℝ := C_band + 2
  have hC_pos : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC_pos, ?_⟩
  let X_top : ℝ :=
    max 16 (Real.exp (max (D_cut : ℝ) (3 * (10 : ℝ) ^ C_band + 2)))
  filter_upwards [eventually_ge_atTop X_top] with X hX
  have hX16 : (16 : ℝ) ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hexp_le_X : Real.exp (max (D_cut : ℝ) (3 * (10 : ℝ) ^ C_band + 2)) ≤ X :=
    (le_max_right _ _).trans hX
  have hlogX_big : max (D_cut : ℝ) (3 * (10 : ℝ) ^ C_band + 2) ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le_X
    rwa [Real.log_exp] at h
  have hDcut_le_logX : (D_cut : ℝ) ≤ Real.log X := (le_max_left _ _).trans hlogX_big
  have hconst_le_logX : 3 * (10 : ℝ) ^ C_band + 2 ≤ Real.log X :=
    (le_max_right _ _).trans hlogX_big
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have : (0 : ℝ) ≤ 3 * (10 : ℝ) ^ C_band := by positivity
    linarith
  have hflX_ge1 : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff X).mpr (by linarith)
  rw [highlyCompositeCount_eq_card_filter X]
  set H_X : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter IsHighlyComposite
  let M_bands : ℕ := Nat.log 2 ⌊X⌋₊ + 1
  let H_small : Finset ℕ := H_X.filter (fun A => σ 0 A < D_cut)
  let H_m : ℕ → Finset ℕ := fun m =>
    H_X.filter (fun A => D_cut ≤ σ 0 A ∧ 2 ^ m ≤ σ 0 A ∧ σ 0 A < 2 ^ (m + 1))
  -- Cover `H_X` by `H_small` and `⋃_{m < M_bands} H_m m`
  have hcov : H_X ⊆ H_small ∪ (Finset.range M_bands).biUnion H_m := by
    intro A hA_mem
    rcases lt_or_ge (σ 0 A) D_cut with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA_mem, hlt⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      obtain ⟨hA_Icc, hA_hc⟩ := Finset.mem_filter.mp hA_mem
      have hA_le_fl : A ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hA_Icc).2
      have hσA_pos : 0 < σ 0 A := sigma_zero_pos hA_hc.1
      have hσA_le_fl : σ 0 A ≤ ⌊X⌋₊ := (sigma_zero_le_self hA_hc.1).trans hA_le_fl
      let m := Nat.log 2 (σ 0 A)
      have hm_lt : m < M_bands := Nat.lt_succ_of_le (Nat.log_mono_right hσA_le_fl)
      refine ⟨m, Finset.mem_range.mpr hm_lt, Finset.mem_filter.mpr ⟨hA_mem, hge, ?_, ?_⟩⟩
      · exact Nat.pow_log_le_self 2 hσA_pos.ne'
      · exact Nat.lt_pow_succ_log_self one_lt_two (σ 0 A)
  -- Bound `#H_small ≤ D_cut` via injectivity of `σ 0` on highly composite numbers
  have hsmall_le : H_small.card ≤ D_cut := by
    have hmaps : Set.MapsTo (fun A => σ 0 A) (↑H_small) (↑(Finset.range D_cut)) := by
      intro A hA
      rw [Finset.mem_coe] at hA ⊢
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hA).2
    have hinj : Set.InjOn (fun A => σ 0 A) (↑H_small) := by
      intro A₁ hA₁ A₂ hA₂ hσ_eq
      rw [Finset.mem_coe] at hA₁ hA₂
      have hhc1 : IsHighlyComposite A₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₁).1).2
      have hhc2 : IsHighlyComposite A₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₂).1).2
      rcases lt_trichotomy A₁ A₂ with hlt | rfl | hgt
      · exact absurd hσ_eq (hhc2.2 A₁ hhc1.1 hlt).ne
      · rfl
      · exact absurd hσ_eq.symm (hhc1.2 A₂ hhc2.1 hgt).ne
    calc H_small.card ≤ (Finset.range D_cut).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = D_cut := Finset.card_range D_cut
  -- Bound `#(H_m m) ≤ (10 * log X) ^ C_band` for every `m ∈ range M_bands`
  have hband_m_le :
      ∀ m ∈ Finset.range M_bands, ((H_m m).card : ℝ) ≤ (10 * Real.log X) ^ C_band := by
    intro m _
    rcases (H_m m).eq_empty_or_nonempty with hemp | ⟨A_min, hAmin_mem⟩
    · rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    · obtain ⟨hAmin_HX, hDcut_le, h2m_le, h_lt_2m1⟩ := Finset.mem_filter.mp hAmin_mem
      obtain ⟨hAmin_Icc, hAmin_hc⟩ := Finset.mem_filter.mp hAmin_HX
      have hAmin_le_X : (A_min : ℝ) ≤ X :=
        (Nat.le_floor_iff hX_pos.le).mp (Finset.mem_Icc.mp hAmin_Icc).2
      set D : ℕ := 2 ^ m
      have h2m1_eq : 2 ^ (m + 1) = 2 * D := by dsimp [D]; ring
      have hmax_lt_D : max 2 D_thresh < D := by
        dsimp [D_cut] at hDcut_le
        omega
      have h2_le_D : 2 ≤ D := (le_max_left 2 D_thresh).trans_lt hmax_lt_D |>.le
      have hDthresh_lt_D : D_thresh < D := (le_max_right 2 D_thresh).trans_lt hmax_lt_D
      obtain ⟨ε₀, N_star, hε₀_pos, _, hD_lt_sup, hN_zero, hN_le_D, hD_lt_2N⟩ :=
        exists_zeroBenefit_for_divisor_target D h2_le_D
      have hε₀_lt_thresh : ε₀ < ε_thresh := by
        by_contra! hge_th
        have hanti := sigma_zero_superiorHCN_anti hε_thresh_pos hge_th
        change σ 0 (superiorHCN ε₀) ≤ D_thresh at hanti
        omega
      set x₀ : ℝ := (2 : ℝ) ^ (1 / ε₀)
      have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos two_pos _
      have hX_band_le_x₀ : X_band ≤ x₀ := by
        have hlogXb_pos : 0 < Real.log X_band := Real.log_pos hX_band_gt1
        have h1 : Real.log X_band ≤ (1 / ε₀) * Real.log 2 := by
          have := (le_div_iff₀ hlogXb_pos).mp hε₀_lt_thresh.le
          rw [one_div_mul_eq_div, le_div_iff₀ hε₀_pos]
          linarith
        have hlogx₀ : Real.log x₀ = (1 / ε₀) * Real.log 2 := Real.log_rpow two_pos _
        rw [← Real.exp_log (zero_lt_one.trans hX_band_gt1), ← Real.exp_log hx₀_pos]
        exact Real.exp_le_exp.mpr (h1.trans_eq hlogx₀.symm)
      have hN_le_Amin : N_star ≤ A_min :=
        hN_zero.le_of_sigma_zero_le hε₀_pos hAmin_hc.1 (hN_le_D.trans h2m_le)
      have hN_le_X : (N_star : ℝ) ≤ X := (Nat.cast_le.mpr hN_le_Amin).trans hAmin_le_X
      have hx₀_le_10logX : x₀ ≤ 10 * Real.log X := by
        have h1 := hN_zero.x_le_ten_mul_log hε₀_pos (hX_band_6M.trans hX_band_le_x₀)
        have h2 : Real.log (N_star : ℝ) ≤ Real.log X :=
          Real.log_le_log (Nat.cast_pos.mpr hN_zero.1) hN_le_X
        linarith
      have hHm_spec :
          ∀ A ∈ H_m m, IsHighlyComposite A ∧ σ 0 N_star ≤ σ 0 A ∧ σ 0 A ≤ 4 * σ 0 N_star := by
        intro A hAm
        obtain ⟨hAHX, _, hA_low, hA_high⟩ := Finset.mem_filter.mp hAm
        exact ⟨(Finset.mem_filter.mp hAHX).2, hN_le_D.trans hA_low, by omega⟩
      calc ((H_m m).card : ℝ)
          ≤ x₀ ^ C_band := hband_count hε₀_pos hX_band_le_x₀ hN_zero (H_m m) hHm_spec
        _ ≤ (10 * Real.log X) ^ C_band :=
            Real.rpow_le_rpow hx₀_pos.le hx₀_le_10logX hC_band_pos.le
  -- Bound `(M_bands : ℝ) ≤ 3 * Real.log X`
  have hMbands_le : (M_bands : ℝ) ≤ 3 * Real.log X := by
    have hpow_le : ((2 ^ Nat.log 2 ⌊X⌋₊ : ℕ) : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le hX_pos.le)
    have hlog_pow : (Nat.log 2 ⌊X⌋₊ : ℝ) * Real.log 2 ≤ Real.log X := by
      have h := Real.log_le_log (by positivity) hpow_le
      rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    have hnat_le : (Nat.log 2 ⌊X⌋₊ : ℝ) ≤ 2 * Real.log X := by nlinarith
    have heq : (M_bands : ℝ) = (Nat.log 2 ⌊X⌋₊ : ℝ) + 1 := by dsimp [M_bands]; push_cast; rfl
    linarith
  -- Combine small + dyadic band counts
  have htotal_nat :
      H_X.card ≤ H_small.card + ∑ m ∈ Finset.range M_bands, (H_m m).card := by
    calc H_X.card
        ≤ (H_small ∪ (Finset.range M_bands).biUnion H_m).card := Finset.card_le_card hcov
      _ ≤ H_small.card + ((Finset.range M_bands).biUnion H_m).card := Finset.card_union_le _ _
      _ ≤ H_small.card + ∑ m ∈ Finset.range M_bands, (H_m m).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have htotal_real :
      (H_X.card : ℝ) ≤
        (D_cut : ℝ) + (3 * Real.log X) * (10 * Real.log X) ^ C_band := by
    calc (H_X.card : ℝ)
        ≤ (H_small.card : ℝ) + ∑ m ∈ Finset.range M_bands, ((H_m m).card : ℝ) := by
          exact_mod_cast htotal_nat
      _ ≤ (D_cut : ℝ) + ∑ _m ∈ Finset.range M_bands, (10 * Real.log X) ^ C_band :=
          add_le_add (Nat.cast_le.mpr hsmall_le) (Finset.sum_le_sum hband_m_le)
      _ = (D_cut : ℝ) + (M_bands : ℝ) * (10 * Real.log X) ^ C_band := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (D_cut : ℝ) + (3 * Real.log X) * (10 * Real.log X) ^ C_band := by
          gcongr
  have hDcut_pow : (D_cut : ℝ) ≤ (Real.log X) ^ (C_band + 1) := by
    calc (D_cut : ℝ) ≤ Real.log X := hDcut_le_logX
      _ = (Real.log X) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Real.log X) ^ (C_band + 1) :=
          Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
  have hterm2_eq :
      (3 * Real.log X) * (10 * Real.log X) ^ C_band =
        (3 * (10 : ℝ) ^ C_band) * (Real.log X) ^ (C_band + 1) := by
    rw [Real.mul_rpow (by norm_num) (by linarith),
      Real.rpow_add (by linarith : 0 < Real.log X) C_band 1, Real.rpow_one]
    ring
  calc (H_X.card : ℝ)
      ≤ (D_cut : ℝ) + (3 * (10 : ℝ) ^ C_band) * (Real.log X) ^ (C_band + 1) := by
        rwa [hterm2_eq] at htotal_real
    _ ≤ (Real.log X) ^ (C_band + 1) + (3 * (10 : ℝ) ^ C_band) * (Real.log X) ^ (C_band + 1) :=
        add_le_add hDcut_pow le_rfl
    _ = (1 + 3 * (10 : ℝ) ^ C_band) * (Real.log X) ^ (C_band + 1) := by ring
    _ ≤ Real.log X * (Real.log X) ^ (C_band + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (Real.log X) ^ (1 : ℝ) * (Real.log X) ^ (C_band + 1) := by rw [Real.rpow_one]
    _ = (Real.log X) ^ C := by
        rw [← Real.rpow_add (by linarith)]
        dsimp [C]; congr 1; ring

/-- **JSP-000315 — Two-Sided Polynomial-in-`log x` Growth of Highly Composite Numbers
(Erdős 1944 + Nicolas 1971, under `ShortIntervalPrimeHypothesis`):**
There exist constants `0 < c` and `1 + c ≤ C` such that
`(log x)^(1 + c) ≤ Q(x) ≤ (log x)^C` for all sufficiently large `x`. -/
theorem jsp_000315_highly_composite_growth_of_shortInterval
    (h_short : ShortIntervalPrimeHypothesis) :
    ∃ c C : ℝ, 0 < c ∧ 1 + c ≤ C ∧
      ∀ᶠ x : ℝ in atTop,
        (Real.log x) ^ (1 + c) ≤ (highlyCompositeCount x : ℝ) ∧
          (highlyCompositeCount x : ℝ) ≤ (Real.log x) ^ C := by
  obtain ⟨c, hc_pos, h_low⟩ := erdos_1944_lower_bound_of_shortInterval h_short
  obtain ⟨C₀, _, h_up⟩ := nicolas_1971_upper_bound_of_shortInterval h_short
  let C : ℝ := max C₀ (1 + c)
  refine ⟨c, C, hc_pos, le_max_right _ _, ?_⟩
  filter_upwards [h_low, h_up, eventually_ge_atTop (Real.exp 1)] with x hx_low hx_up hx_exp
  have hlog_ge1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hx_exp
    rwa [Real.log_exp] at h
  exact ⟨hx_low, hx_up.trans (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (le_max_left _ _))⟩

/-- **Negative Resolution of Erdős Problem #381 (Asymptotic `≫_k` Formulation,
under `ShortIntervalPrimeHypothesis`):**
It is *false* that for every integer `k ≥ 1`, `Q(x) ≫_k (log x)^k` eventually. -/
theorem erdos_381_neg_of_shortInterval (h_short : ShortIntervalPrimeHypothesis) :
    ¬ ∀ k : ℕ, 1 ≤ k →
      ∃ c_k : ℝ, 0 < c_k ∧
        ∀ᶠ x : ℝ in atTop, c_k * (Real.log x) ^ k ≤ (highlyCompositeCount x : ℝ) := by
  intro h_all
  obtain ⟨C, _hC_pos, h_up⟩ := nicolas_1971_upper_bound_of_shortInterval h_short
  let k : ℕ := ⌊C⌋₊ + 2
  have hk1 : 1 ≤ k := by omega
  have hC1_le_k : C + 1 ≤ (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one C
    have heq : (k : ℝ) = (⌊C⌋₊ : ℝ) + 2 := by dsimp [k]; push_cast; rfl
    linarith
  obtain ⟨c_k, hc_k_pos, h_low⟩ := h_all k hk1
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (h_low.and h_up)
  let x : ℝ := max X₀ (Real.exp (max 2 (1 / c_k + 1)))
  obtain ⟨hx_low, hx_up⟩ := hX₀ x (le_max_left _ _)
  have hexp_le : Real.exp (max 2 (1 / c_k + 1)) ≤ x := le_max_right _ _
  have hlog_ge : max 2 (1 / c_k + 1) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hlog_ge1 : 1 ≤ Real.log x := by linarith [le_max_left (2 : ℝ) (1 / c_k + 1)]
  have hlog_gt_inv : 1 / c_k < Real.log x := by linarith [le_max_right (2 : ℝ) (1 / c_k + 1)]
  have hpow_ge : (Real.log x) ^ C * Real.log x ≤ (Real.log x) ^ k := by
    rw [← Real.rpow_natCast (Real.log x) k]
    calc (Real.log x) ^ C * Real.log x
        = (Real.log x) ^ C * (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (Real.log x) ^ (C + 1) := (Real.rpow_add (by linarith) C 1).symm
      _ ≤ (Real.log x) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 hC1_le_k
  have hstrict : (Real.log x) ^ C < c_k * (Real.log x) ^ k := by
    have h1 : 1 < c_k * Real.log x := by linarith [(div_lt_iff₀ hc_k_pos).mp hlog_gt_inv]
    have hLC_pos : 0 < (Real.log x) ^ C := Real.rpow_pos_of_pos (by linarith) C
    calc (Real.log x) ^ C
        = (Real.log x) ^ C * 1 := (mul_one _).symm
      _ < (Real.log x) ^ C * (c_k * Real.log x) := mul_lt_mul_of_pos_left h1 hLC_pos
      _ = c_k * ((Real.log x) ^ C * Real.log x) := by ring
      _ ≤ c_k * (Real.log x) ^ k := mul_le_mul_of_nonneg_left hpow_ge hc_k_pos.le
  linarith

/-- **Negative Resolution of Erdős Problem #381 (Monic `(log x)^k` Formulation,
Erdős 1944, p. 130, under `ShortIntervalPrimeHypothesis`):**
It is *false* that for every integer `k ≥ 1`, `(log x)^k ≤ Q(x)` eventually. -/
theorem erdos_381_neg_monic_of_shortInterval (h_short : ShortIntervalPrimeHypothesis) :
    ¬ ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ x : ℝ in atTop, (Real.log x) ^ k ≤ (highlyCompositeCount x : ℝ) := by
  intro h_monic
  refine erdos_381_neg_of_shortInterval h_short fun k hk => ⟨1, zero_lt_one, ?_⟩
  simpa using h_monic k hk

end Erdos381


