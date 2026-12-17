module

public import Erdos381
public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Axiom & Completeness Audit (`Audit.lean`)

Authors: Tyler Wildberger (ORCID: 0009-0004-8896-0539) and Anugya Sood (Department of Philosophy,
The Hebrew University of Jerusalem, ORCID: 0009-0007-0497-5998)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Verifies at elaboration time that **every foundational, Diophantine, Padé-irrationality,
zero-free-region, zero-density, Hoheisel, Erdős (1944), Nicolas (1971), and `Erdos381Challenge`
theorem** depends **strictly** on standard classical Lean foundations
`[propext, Classical.choice, Quot.sound]`, with **zero `sorryAx`**, **zero custom axioms**, and
**zero `Lean.ofReduceBool` / `native_decide` compiler-trust axioms**.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let stdAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let verifiedComplete : List Name := [
    -- Module 1 (`Erdos381/Basic.lean`): Ramanujan-Erdős structural lemmas
    ``Erdos381.isHighlyComposite_iff_divisors_card,
    ``Erdos381.highlyCompositeCount_natCast,
    ``Erdos381.factorization_anti_of_isHighlyComposite,
    ``Erdos381.primorial_maxPrimeFac_le,
    ``Erdos381.pow_factorization_lt_maxPrime_pow,
    ``Erdos381.exists_pos_constants_maxPrimeFac_log_bounds,
    ``Erdos381.eventually_erdos_lemma_two,
    ``Erdos381.eventually_erdos_lemma_three,
    -- Module 2 (`Erdos381/AnalyticTools.lean`): Dirichlet & Ramanujan-Nicolas SHCN envelope
    ``Erdos381.objective_eq_superiorHCN_mul_exp_neg_benefit,
    ``Erdos381.benefit_le_of_sigma_zero_le,
    ``Erdos381.localGain_optExp_sub_ge_of_dist_ge_two,
    -- Module 3 (`Erdos381/Log2Log3Measure.lean`): Baker-free Padé irrationality measure of log₂(3/2)
    ``Erdos381.irrationality_measure_log2_three_halves,
    ``Erdos381.irrationality_measure_log2_three_halves_pow,
    -- Module 4 (`Erdos381/LowerBound.lean`): Erdős (1944) dual prime-swap & lower bound
    ``Erdos381.dual_swap_strict_divisor_gain,
    ``Erdos381.erdos_pointwise_next_hcn_gap_of_shortInterval,
    ``Erdos381.erdos_1944_lower_bound_of_shortInterval,
    -- Module 5 (`Erdos381/UpperBound.lean`): Nicolas (1971) SHCN benefit mesh & upper bound
    ``Erdos381.exists_zeroBenefit_for_divisor_target,
    ``Erdos381.cf_free_dirichlet_benefit_mesh,
    ``Erdos381.nicolas_theorem_1_of_shortInterval,
    ``Erdos381.nicolas_prop_5_of_shortInterval,
    ``Erdos381.nicolas_prop_6_hatched_zone,
    ``Erdos381.nicolas_1971_upper_bound_of_shortInterval,
    -- Module 6 (`Erdos381/HoheiselZFR.lean`): Weyl-van der Corput & Littlewood zero-free region
    ``Erdos381.weyl_iterated_bound,
    ``Erdos381.landau_logDeriv_decomposition,
    ``Erdos381.littlewood_zero_free_region,
    -- Module 7 (`Erdos381/HoheiselZeroDensity.lean`): Euler-Maclaurin & Carlson L² zero density
    ``Erdos381.riemannZeta_eulerMaclaurin_order4,
    ``Erdos381.unit_box_riemannZetaZeros_ncard_le,
    ``Erdos381.exists_horizontal_cut_logDeriv_bound,
    ``Erdos381.exists_vertical_half_line_logDeriv_bound,
    ``Erdos381.carlson_zero_density,
    -- Module 8 (`Erdos381/Hoheisel.lean`): Unconditional Hoheisel & Erdős #381 / JSP-000315
    ``Erdos381.hoheisel_short_interval_primes,
    ``Erdos381.erdos_pointwise_next_hcn_gap,
    ``Erdos381.erdos_1944_lower_bound,
    ``Erdos381.nicolas_1971_upper_bound,
    ``Erdos381.jsp_000315_highly_composite_growth,
    ``Erdos381.erdos_381_neg,
    ``Erdos381.erdos_381_neg_monic,
    -- Challenge / Solution public exports (`Solution.lean`):
    ``Erdos381Challenge.erdos_pointwise_next_hcn_gap,
    ``Erdos381Challenge.erdos_1944_lower_bound,
    ``Erdos381Challenge.nicolas_1971_upper_bound,
    ``Erdos381Challenge.jsp_000315_highly_composite_growth,
    ``Erdos381Challenge.jsp_000315_highly_composite_growth_nat,
    ``Erdos381Challenge.erdos_381_neg,
    ``Erdos381Challenge.erdos_381_neg_monic
  ]
  for thm in verifiedComplete do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ stdAllowed then
        throwError m!"Disallowed axiom in sorry-free theorem {thm}: {ax}"

#print axioms Erdos381.irrationality_measure_log2_three_halves
#print axioms Erdos381.littlewood_zero_free_region
#print axioms Erdos381.carlson_zero_density
#print axioms Erdos381.hoheisel_short_interval_primes
#print axioms Erdos381.erdos_pointwise_next_hcn_gap
#print axioms Erdos381.erdos_1944_lower_bound
#print axioms Erdos381.nicolas_1971_upper_bound
#print axioms Erdos381.jsp_000315_highly_composite_growth
#print axioms Erdos381.erdos_381_neg
#print axioms Erdos381.erdos_381_neg_monic
#print axioms Erdos381Challenge.erdos_pointwise_next_hcn_gap
#print axioms Erdos381Challenge.erdos_1944_lower_bound
#print axioms Erdos381Challenge.nicolas_1971_upper_bound
#print axioms Erdos381Challenge.jsp_000315_highly_composite_growth
#print axioms Erdos381Challenge.jsp_000315_highly_composite_growth_nat
#print axioms Erdos381Challenge.erdos_381_neg
#print axioms Erdos381Challenge.erdos_381_neg_monic
#check Erdos381Challenge.erdos_pointwise_next_hcn_gap
#check Erdos381Challenge.erdos_1944_lower_bound
#check Erdos381Challenge.nicolas_1971_upper_bound
#check Erdos381Challenge.jsp_000315_highly_composite_growth
#check Erdos381Challenge.jsp_000315_highly_composite_growth_nat
#check Erdos381Challenge.erdos_381_neg
#check Erdos381Challenge.erdos_381_neg_monic
