# JSP-000315 / Erdős Problem #381 — Complete Lean 4.36.0 Engineering Blueprint

**Co-Authors:** Tyler Wildberger ([ORCID: `0009-0004-8896-0539`](https://orcid.org/0009-0004-8896-0539)) and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*, [ORCID: `0009-0007-0497-5998`](https://orcid.org/0009-0007-0497-5998); ISF MAPATZ Grant No. 399/23)  
**Target Toolchain:** `leanprover/lean4:v4.36.0` (100% stock Mathlib `v4.36.0`; **`0` `sorry`s in `Solution.lean` and all proof/audit modules**, with [`Challenge.lean`](../Challenge.lean) containing only the `7` intentional Palomar `lake comparator` challenge target `sorry` placeholders and `0` `sorry`s in definitions; `0` `native_decide`; `0` custom axioms)  
**Multi-Kernel Verification Record:** Verified in Palomar CI (`PalomarSubmission` workflow `50507811807`, submission `jrcezqt8gj0r`, commit `02a1870e2cd45846315ddce633f176a27f5c58ef`; earlier pre-polish revision `df8f618ccf9eb6039b2b2c75bbd14b88054ee990` verified in workflow `50407462039`) across Lean `4.36.0`'s default C++ kernel, Lean `4.36.0`'s `nanoda_bin`, and Palomar's separately pinned **`con-ron` release binary from Lean `v4.37.0-rc2`** (`accepted 73245 declarations (--verified)`), and separately replayed locally by the authors on initial proof commit `f31d16831964a8589435bd771a261e262c4b1e76` (identical Lean proof terms) using Lean `4.36.0`'s bundled `con-ron` (`73,241` declarations) and `nanoda_bin`, `leanchecker --fresh Solution`, `leanchecker-paranoid`, and `lean4export 3.1.0` NDJSON checks via `con-leche --verified` (`73,237` declarations) and `lean4lean --import` (`73,238` declarations).  
**Companion Quantitative Sanity Suite:** [`blueprint/verify_bounds.py`](verify_bounds.py) (verified exit `0`; performs exact `Fraction` denominator-clearing and $R=14$ binomial residue checks for $m = 1, \dots, 5$ and exact DP enumeration of highly composite numbers $\le 10^{13}$, paired with 340-digit `Decimal` series tolerance checks, $0.001$-step rational-grid sampling of $g(y)$, and floating-point exponent estimates — all interval-wide inequalities and asymptotic bounds are certified in Lean)

---

## 1. Primary-Source & Public-Repository Audit

### 1.1 Primary Sources Audited (`references/`)
1. **P. Erdős (1944), *On highly composite numbers*, J. London Math. Soc. 19, 130–133** (`references/Erdos_1944_On_Highly_Composite_Numbers_JLMS.pdf`, 4 pp.):
   - Proves that for every sufficiently large highly composite number $n$, the next highly composite number $n'$ satisfies $n < n' < n(1 + (\log n)^{-c})$, yielding $Q(x) \ge (\log x)^{1+c}$ for $x \ge x_0$ (with $c < \frac{1 - \tau}{4} = \frac{3}{32}$ under Ingham's $\tau = 5/8$; Erdős's Footnote § on p. 130 explicitly notes that *Hoheisel's original theorem with any constant $\tau < 1$ suffices*).
   - Asks whether $Q(x) > (\log x)^k$ eventually for every $k \ge 1$ (**Erdős Problem #381**).
2. **J.-L. Nicolas (1970/1971), *Répartition des nombres hautement composés de Ramanujan*, Séminaire de Théorie des Nombres de Bordeaux (1969–1970, exp. 21, 18 pp.) & Canad. J. Math. 23 (1971), 116–130** (`references/Nicolas_1969_1971_Repartition_HCN_Bordeaux.pdf`):
   - Introduces the **benefit** $\operatorname{b\acute{e}n}_\varepsilon(M) := \varepsilon \log(M/N_\varepsilon) - \log(d(M)/d(N_\varepsilon)) \ge 0$ relative to Ramanujan's superior highly composite number $N = N_\varepsilon$.
   - Proves **Théorème 1** ($\operatorname{b\acute{e}n}_\varepsilon(A) \le C x^{-\gamma}$ for $x = 2^{1/\varepsilon}$ and $\gamma > 0$), **Proposition 5** ($|v_\lambda(A) - v_\lambda(N)| \le 1$ for every prime $\lambda$), **Proposition 6** (hatched-zone localization around $x_k = x^{\log_2(1+1/k)}$), **Théorème 3** ($Q(N') - Q(N) = O((\log N)^{c_3})$ between consecutive superior highly composite numbers), and **Théorème 4** ($Q(X) = O((\log X)^{1+c_3})$, hence $\exists C > 0,\ \forall^\infty x,\ Q(x) \le (\log x)^C$), resolving Erdős #381 negatively.
3. **J.-L. Nicolas (1988), *On highly composite numbers*, in *Ramanujan Revisited*, Academic Press, 215–244** (`references/Nicolas_1988_On_Highly_Composite_Numbers_Survey.pdf`, 16 pp.):
   - Surveys the structure of $Q(X)$ and cites T. H. Tran (*C. R. Acad. Sci. Paris* **282**, 1976, A939–A942), demonstrating that if $\theta = \frac{\log(3/2)}{\log 2}$ is replaced in the convex-envelope model by a Liouville number, the polynomial bound $Q(X) \le (\log X)^C$ fails along a subsequence.
4. **A. Bouchelaghem, Y. He, Y. Li, Q. Wu (2024), *On the linear independence measures of logarithms of rational numbers. II*, J. Korean Math. Soc. 61 (2), 293–307** (`https://doi.org/10.4134/JKMS.j230159`):
   - Theorem 3.1 / Corollary 3.3 ($a = 3, m = 1$) constructs explicit 1D real Padé integrals on $[35, 40]$ and $[40, 42]$ yielding an effective polynomial linear independence measure for $(1, \log(4/3), \log(9/8))$, hence for $(1, \log 2, \log 3)$ and $\theta = \frac{\log(3/2)}{\log 2}$, with **zero Baker theory**. Below (§3.2 and §5.4) we adapt their construction (`relationship: adapts` in `formalization.yaml`) by specializing to even half-degrees $n = 4m$ (making the integrand strictly positive) and using a pure real-algebra binomial bound at $R = 14$ plus a rational piecewise bracket with shift $m' = \lceil \frac{21}{20} m \rceil$.
5. **G. Hoheisel (1930), *Primzahlprobleme in der Analysis*, Sitzungsberichte der Preussischen Akademie der Wissenschaften, Physikalisch-Mathematische Klasse (1930), 580–588** ([zbMATH / JFM `56.0172.02`](https://zbmath.org/56.0172.02)):
   - Proves the unconditional existence of primes in short intervals $(y, y + y^{\tau_0}]$ for a fixed exponent $\tau_0 \in (0, 1)$ via Littlewood's zero-free region and Carlson's $L^2$ zero-density estimate for $\zeta(s)$.

### 1.2 Checked Public Repositories & Catalog Status (`2026-12-18`)
- **The Justin Sun Prize Catalog (`TheJustinSunPrize/awards`, `problems/catalog-0301-0400.md`, entry `JSP-000315`, checked `2026-12-18`):**
  - Title/Task: *"Determine the growth of the counting function of highly composite numbers, whose divisor counts exceed those of all smaller positive integers."*
  - Metadata: Erdős #381, `Solved`, `Lean proof: No`, references `[Er44], [Ni71]`.
- **Checked Upstream Catalogs (`google-deepmind/formal-conjectures` `main` and `erdosproblems.com/381`, checked `2026-12-18`):**
  - At the checked `google-deepmind/formal-conjectures` `main` revision on `2026-12-18`, `FormalConjectures/ErdosProblems/381.lean` was absent, and `erdosproblems.com/381` recorded no linked Lean formalization. (We make no claim beyond those checked repositories and catalog snapshots.)
- **Specification Boundary ([`Challenge.lean`](../Challenge.lean) & [`Solution.lean`](../Solution.lean)):**
  - All seven compared declarations live in `namespace Erdos381Challenge` (`comparator.json`) and state **existential** positive growth exponents (`∃ c : ℝ, 0 < c ∧ ...`, `∃ C : ℝ, 0 < C ∧ ...`). Specific internal witness expressions proved inside `Erdos381/*.lean` are documented below to record how those existentials are instantiated, not as separate explicit-constant claims in `Challenge.lean`.

---

## 2. Canonical `Challenge.lean` Definitions & Theorem Statements (`namespace Erdos381Challenge`)

[`Challenge.lean`](../Challenge.lean) (`129` lines) imports stock `Mathlib` exclusively (`0` project imports, `0` `sorry`s in definitions) and declares all **seven** challenge targets in `namespace Erdos381Challenge` (`comparator.json`), each with a deliberate `sorry` placeholder as required by Palomar's `lake comparator` challenge/solution protocol. All seven theorems are repeated verbatim and discharged unconditionally (`0` `sorry`s) in [`Solution.lean`](../Solution.lean) (`145` lines) via `Erdos381`:

```lean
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
There exists a constant `c > 0` such that `(log x)^(1 + c) ≤ Q(x)` for all sufficiently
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
```

> [!IMPORTANT]
> **Equivalence of `erdos_381_neg` and `erdos_381_neg_monic`:**
> Under universal quantification over all integers $k \ge 1$, the positive-constant lower-bound family ($\forall k \ge 1,\ \exists c_k > 0,\ \forall^\infty x,\ c_k (\log x)^k \le Q(x)$) and the monic lower-bound family ($\forall k \ge 1,\ \forall^\infty x,\ (\log x)^k \le Q(x)$) are **mathematically equivalent**: taking $c_k = 1$ yields the positive-constant bound from the monic bound at the same $k$, while a positive-constant bound at exponent $k + 1$ implies $c_{k+1} (\log x)^{k+1} \ge (\log x)^k$ once $\log x \ge 1 / c_{k+1}$. Consequently, their negations `erdos_381_neg` and `erdos_381_neg_monic` are equivalent formulations; including both in `Challenge.lean` and `Solution.lean` directly matches both the `erdosproblems.com/381` asymptotic $Q(x) \gg_k (\log x)^k$ phrasing and Erdős's literal 1944 monic wording without requiring downstream users to unpack the $k \leftrightarrow k + 1$ shift.

---

## 3. Mathematical Soundness Audit & Minimal Stock-Mathlib Reductions

Before listing module specifications, we record three critical mathematical audit findings that prevent fatal dead-ends during Lean formalization.

### 3.1 Why the Formalized Prime-Swap Step Uses Short-Interval Primes (Hoheisel) — And Why 1 Prime in `(y, y + y^τ₀]` Suffices for *Both* Bounds
1. **Audit of the Naive Chebyshev + Pigeonhole Approach:**
   - On a single dyadic prime interval $[x_0, 2x_0]$, Chebyshev's bound $\pi(2x_0) - \pi(x_0) \ge c_0 \frac{x_0}{\log x_0}$ and pigeonhole *individually* yield short intervals of width $x_0^{1-\gamma}$ containing many primes, and likewise *individually* on $[x_0^\theta, (2x_0)^\theta]$ ($\theta = \log_2(3/2) \approx 0.58496$).
   - **Why coupled two-scale prime swaps cannot rely on dyadic pigeonhole alone:** In any highly composite number $n$ or superior highly composite number $N_\varepsilon$ at scale $x = 2^{1/\varepsilon} \asymp \log n$, the transition scales $x_k = x^{\theta_k}$ ($\theta_k = \log_2(1 + 1/k)$) are **multiplicatively coupled** ($\log x_k = \theta_k \log x$). In Erdős's formalized two-scale prime-swap step (`Erdos381/LowerBound.lean`) and Nicolas's comparison-number mesh (`Erdos381/UpperBound.lean`), primes in two distinct layers ($j = 1$ near $P \asymp x$ and $k = 2$ near $q \asymp x^\theta$) must *simultaneously* lie within logarithmic relative width $\eta \le x^{-\gamma}$ of $\log x$ and $\theta \log x$.
   - However, only the **finitely many** layers $k \le K(\gamma) := \lfloor \frac{1}{\gamma \log 2} \rfloor = O_\gamma(1)$ satisfy $x^{\theta_k} \cdot x^{-\gamma} \ge 1$; all layers $k > K(\gamma)$ have interval width $< 1$. Global prime-counting bounds such as Chebyshev's estimates or Mathlib's `WeakPNT` ($\pi(u) \sim u/\log u$) control only intervals of linear width $\varepsilon u$ and only force the populated short-interval support $S$ to have local measure fraction $\Omega(1/\log u) \to 0$.
   - **Motivation from Beurling Generalized Prime Systems:** As illustrated heuristically in the theory of Beurling generalized primes (A. Beurling, *Acta Math.* **68** (1937), 255–291), a global asymptotic $\pi_{\mathcal{P}}(u) \sim u/\log u$ does not by itself prevent localized prime-free gaps of width $u / (\log u)^A$ from occurring at prescribed multiplicatively coupled scales $(u, u^{\log_2(3/2)})$. (We record this strictly to motivate why the formalized pointwise prime-swap construction and comparison-mesh argument require classical short-interval prime distribution input from $\zeta(s)$, rather than claiming or proving a Beurling generalized-prime counterexample for the divisor-record counting function $Q(x)$.)
2. **Minimal Unified Hoheisel Interface (`exists_prime_short_interval`):**
   - Neither Erdős (1944) nor Nicolas (1971) requires the short-interval asymptotic $\pi(y + y^\tau) - \pi(y) \sim \frac{y^\tau}{\log y}$!
   - Both bounds follow cleanly from the **single 1-prime existence statement**:
     $$\exists \tau_0 \in (0, 1),\ \forall^\infty y \in \mathbb{R},\ \exists p \in \mathbb{P},\ y < p \le y + y^{\tau_0}.$$
   - *Verification:* Stepping $h$ times across $(z, z + z^{\tau_0}]$ bounds the $h$-th prime $Q_h$ above $y$ (and $q_h$ below $y$) by $|Q_h - y| \le 2 h y^{\tau_0}$ (for $2 h y^{\tau_0} \le y/2$).
     - In **Erdős (1944)** (`LowerBound.lean`): balancing $\frac{\log P}{N}$ against $\frac{s^2}{q^{1-\tau_0}}$ (where $q > 3\sqrt{P}$ and $s, t \le N = \lfloor P^\alpha \rfloor$) at $\alpha = \frac{1 - \tau_0}{6}$ yields any $0 < c_{\mathrm{gap}} < \frac{1 - \tau_0}{6}$; specifically, the Lean proof of `erdos_pointwise_next_hcn_gap_of_shortInterval` instantiates the existential gap exponent with $c_{\mathrm{gap}} := \frac{\alpha}{2} = \frac{1 - \tau_0}{12}$, and `erdos_1944_lower_bound_of_shortInterval` instantiates the existential counting lower-bound exponent with $c := \frac{c_{\mathrm{gap}}}{2} = \frac{1 - \tau_0}{24}$.
     - In **Nicolas (1971)** (`UpperBound.lean`): $\operatorname{b\acute{e}n}_\varepsilon(W_h) \le \frac{\varepsilon}{x_k} h (Q_h - x_k) \le \frac{2 h^2 \log 2}{x_k^{1-\tau_0} \log x}$ replaces linear $H$ by $H^2$ in Théorème 1, balancing $\frac{8 H^2 \log 2}{x_2^{1-\tau_0} \log x} + 2(\log 2)(c_1 H)^{-1/(\kappa+1)}$ at $H = \lfloor x^{\gamma(\kappa+1)} \rfloor$ with $\gamma = \theta \frac{1 - \tau_0}{2\kappa + 3} > 0$, proving $\operatorname{b\acute{e}n}_\varepsilon(A) \le C_1 x^{-\gamma}$ with zero asymptotic prime-counting input!

### 3.2 Why `bén_ε(A) = O(1)` Is Insufficient for Nicolas — And Our 100% Real, Baker-Free, Contour-Free Irrationality Proof
1. **Audit of Proposition 3 Alone:**
   - Nicolas's Proposition 3 ($\operatorname{b\acute{e}n}_\varepsilon(A) < \varepsilon + \log 2 \le 1$, proved from Bertrand's postulate) combined with Proposition 4 ($|\pi(p_k) - \pi(x_k)| \le C_4 \sqrt{x_k \log x}$, proved from Chebyshev + odd-prime spacing $\ge 2$) bounds profiles across *all* layers $2 \le k \le \log x$ by $\prod_{k=2}^{\log x} \sqrt{x_k} = x^{\frac{1}{2\log 2}\sum_{k \le \log x} \log(1 + 1/k)} = (\log N)^{\Theta(\log \log \log N)}$, which is **super-polynomial**.
   - Truncating the product at a **constant** layer $k' = \lfloor \frac{1}{2^\gamma - 1} \rfloor$ requires Théorème 1 ($\operatorname{b\acute{e}n}_\varepsilon(A) \le C_1 x^{-\gamma}$), which in turn requires a polynomial irrationality measure $|v \theta - u| \ge c_1 v^{-\kappa}$ for $\theta = \frac{\log(3/2)}{\log 2}$ (note that Schneider-type bounds $\exp(-C(\log v)^2)$ as in Laurent 1994 only give $\operatorname{b\acute{e}n}_\varepsilon(A) \le \exp(-c\sqrt{\log x})$, which still leaves $k' \asymp \sqrt{\log x}$ and $(\log X)^{\Theta(\log\log\log X)}$).
2. **100% Real-Algebra & `intervalIntegral` Proof of $|v \theta - u| \ge c_1 v^{-6}$ (`Log2Log3Measure.lean`):**
   - Set $\theta_1 = \log(4/3) = 2\log 2 - \log 3$ and $\theta_2 = \log(9/8) = 2\log 3 - 3\log 2$. Then
     $$v \log(3/2) - u \log 2 = (v - 2u)\theta_1 + (v - u)\theta_2 =: q_1 \theta_1 + q_2 \theta_2.$$
   - Specializing Bouchelaghem–He–Li–Wu (*JKMS* 2024, $a = 3$) to **even half-degrees $n = 4m$** ($m \ge 1$):
     $$F_{4m}(x) := \frac{H(x)^{2m}}{x^{4m+1}(70 - x)^{4m+1}}, \qquad H(x) := (x-28)(x-30)(x-35)^2(x-40)(x-42).$$
   - Because the exponent $2m$ is **even**, writing $y = (x - 35)^2$ gives
     $$F_{4m}(x) = \frac{g(y)^{2m}}{1225 - y} > 0 \quad \text{on } (35, 40) \cup (40, 42), \qquad g(y) := \frac{y(y - 25)(y - 49)}{(1225 - y)^2}.$$
   - Under the exact rescaling $x = 70 w$, $H(70 w) = 70^4 \tilde{H}(w)$ with $\tilde{H}(w) = (5w-2)(7w-3)(2w-1)^2(7w-4)(5w-3) \in \mathbb{Z}[w]$, cancelling $70^{8m+1}$! With $D_{4m} = \operatorname{lcm}(1, \dots, 4m)$ (`Nat.lcmUpto (4 * m)`) and $Q_{4m} = 70 \cdot 2^{2m}$, elementary $p$-adic valuation counting for $p \in \{2, 3, 5, 7\}$ (verified in §5.4 and `verify_bounds.py`) proves the existence of integers $r_{4m}, P_{4m}^{(1)}, \tilde{P}_{4m}^{(2)} \in \mathbb{Z}$ such that:
     $$I_1(4m) := D_{4m} Q_{4m} \int_{35}^{40} F_{4m}(x)\,dx = r_{4m}\theta_1 - P_{4m}^{(1)} > 0,$$
     $$I_2(4m) := D_{4m} Q_{4m} \int_{40}^{42} F_{4m}(x)\,dx = r_{4m}\theta_2 - \tilde{P}_{4m}^{(2)} > 0.$$
   - **Zero Complex Contour / Zero Steepest Descent Bound on $|r_{4m}|$:** Since $H(x) = \sum_{i=0}^6 (-1)^i h_i x^i$ with $h_i > 0$, $H(x)^{2m} = \sum_{j=0}^{12m} (-1)^j c_j x^j$ with $c_j \ge 0$ and $\sum_j c_j \cdot 14^j = H(-14)^{2m}$. Multiplying $A_1 = [x^{4m}](H(x)^{2m}(70-x)^{-(4m+1)})$ by $14^{4m}$ and applying the negative-binomial series at $14/70 = 1/5$ ($70 - 14 = 56$) gives in 10 lines of `Finset.sum` algebra:
     $$|A_1| \le \frac{H(-14)^{2m}}{14^{4m} \cdot 56^{4m+1}} \implies \limsup_{m \to \infty} \frac{\log |r_{4m}|}{4m} \le \sigma_{\text{real}} \approx 6.3421.$$
   - **Zero Laplace Asymptotic / Zero Hata Matrix Elimination:** Pure rational polynomial inequalities (`nlinarith` / `polyrith`) prove:
     - $|g(y)| \le \frac{3975}{10^6}$ on $[0, 25]$ and $|g(y)| \ge \frac{3973}{10^6}$ on $[\frac{21}{2}, \frac{43}{4}]$,
     - $|g(y)| \le \frac{3882}{10^6}$ on $[25, 49]$ and $|g(y)| \ge \frac{3880}{10^6}$ on $[\frac{155}{4}, 39]$.
     Since $\frac{\log(3975 / 3880)}{\log(3973 / 3882)} \approx 1.0440 < 1.05$, evaluating $r_{4\tilde{m}}(q_1 \theta_1 + q_2 \theta_2) = q_1 I_1(4\tilde{m}) + q_2 I_2(4\tilde{m}) + N_{\tilde{m}}$ at **two indices** $\tilde{m} \in \{m, m'\}$ with $m' = \lceil 1.05 m \rceil$ guarantees that $\frac{I_2(4m')/I_1(4m')}{I_2(4m)/I_1(4m)} < \frac{1}{3}$ for $m \ge m_0$, so $q_1 I_1 + q_2 I_2$ cannot cancel at both $m$ and $m'$ even when $N_m = N_{m'} = 0$! This proves $|v \theta - u| \ge c_1 v^{-\kappa}$ with $\kappa = 5.8 < 6$ (`verify_bounds.py`: `kappa_real = 5.7575`).

### 3.3 Continued-Fraction-Free Dirichlet Mesh Lemma for Nicolas Théorème 1
In Nicolas (1971, pp. 8–9), continued-fraction convergents $u_n / v_n$ of $\theta$ are used to bound the maximum gap among $\{ \{h\theta\} : -H \le h \le H \} \cup \{0, 1\}$. We eliminate **all** continued-fraction machinery in 5 lines using stock Mathlib's `Real.exists_int_int_abs_mul_sub_le` (`Mathlib.NumberTheory.DiophantineApproximation.Basic`):
- Given $|v \theta - u| \ge c_1 v^{-\kappa}$ and $H \ge \lceil 1/c_1 \rceil$, set $Q := \lfloor (c_1 H)^{1/(\kappa+1)} \rfloor \ge 1$.
- `Real.exists_int_int_abs_mul_sub_le θ Q_pos` gives $1 \le v \le Q$ and $u \in \mathbb{Z}$ with $\eta := |v\theta - u| \le \frac{1}{Q+1}$.
- Setting $\sigma := \operatorname{sgn}(v\theta - u) \in \{\pm 1\}$ and $h_m := m \sigma v$ for $0 \le m \le M := \lfloor 1/\eta \rfloor$, we have $|h_m| \le \frac{v}{\eta} \le \frac{v^{\kappa+1}}{c_1} \le \frac{Q^{\kappa+1}}{c_1} \le H$, and Nicolas's divisor-log shifts $\delta_{h_m} = \log(d(M_{h_m})/d(N))$ satisfy the **exact arithmetic progression** $\delta_{h_m} = m \eta \log 2 \in [0, \log 2)$ with uniform step $\eta \log 2 \le 2(\log 2)(c_1 H)^{-1/(\kappa+1)}$!

---

## 4. Module Architecture & Dependency DAG (`12` Modules, `24,045` Lines)

```mermaid
flowchart TD
    Basic["Erdos381/Basic.lean (1,556 lines)<br/>d(n), HCN records, Q(x), monotone exponents, Erdos 1944 Lemmas 1-3"]
    Tools["Erdos381/AnalyticTools.lean (1,186 lines)<br/>Dirichlet approx, Chebyshev bounds, SHCN envelope & benefit"]
    Measure["Erdos381/Log2Log3Measure.lean (2,371 lines)<br/>Adapted BHLW (2024) real Pade proof: |v * theta - u| >= c_1 * v^(-6)"]
    ZFR["Erdos381/HoheiselZFR.lean (5,249 lines)<br/>Weyl-van der Corput + Landau-Borel-Caratheodory -> Littlewood ZFR"]
    ZD["Erdos381/HoheiselZeroDensity.lean (4,858 lines)<br/>4th-order Euler-Maclaurin + Moebius mollifier -> Carlson L^2"]
    Hoh["Erdos381/Hoheisel.lean (3,891 lines)<br/>Cubic B-spline Mellin + dslope -> Hoheisel 1930 & top-level theorems"]
    Low["Erdos381/LowerBound.lean (1,018 lines)<br/>Erdos 1944 dual swap & Q(x) >= (log x)^(1+c)"]
    Up["Erdos381/UpperBound.lean (3,505 lines)<br/>Finite tie-toggling + Dirichlet mesh -> Nicolas 1971: Q(x) <= (log x)^C"]
    Lib["Erdos381.lean (25 lines)<br/>Umbrella library import"]
    Chall["Challenge.lean (129 lines)<br/>7 stock-Mathlib Erdos381Challenge targets (7 deliberate sorrys)"]
    Sol["Solution.lean (145 lines, 0 sorrys)<br/>Discharges all 7 Challenge.lean targets (comparator.json)"]
    Aud["Audit.lean (112 lines, 0 sorrys)<br/>Intra-repo compile-time collectAxioms check across 37 theorems"]

    Basic --> Tools
    Basic --> Low
    Tools --> Low
    Tools --> Up
    Measure --> Up
    ZFR --> Hoh
    ZD --> Hoh
    Low --> Hoh
    Up --> Hoh
    Hoh --> Lib
    Lib --> Sol
    Chall -. "lake comparator" .-> Sol
    Lib --> Aud
    Sol --> Aud
```

> [!TIP]
> **Blueprint Section-to-Module Realization Map:**
> In the detailed mathematical specifications below (§5.1–§5.8), §5.1–§5.2 are realized in `Erdos381/Basic.lean`; §5.3 is realized across `Erdos381/AnalyticTools.lean` and `Erdos381/UpperBound.lean`; §5.4 is realized in `Erdos381/Log2Log3Measure.lean`; §5.5 is split across `Erdos381/HoheiselZFR.lean`, `Erdos381/HoheiselZeroDensity.lean`, and `Erdos381/Hoheisel.lean`; §5.6 is realized in `Erdos381/LowerBound.lean`; §5.7 is realized in `Erdos381/UpperBound.lean`; and §5.8's top-level combinations and public `Erdos381Challenge` exports are realized in `Erdos381/Hoheisel.lean` and `Solution.lean`.

---

## 5. File-by-File, Lemma-by-Lemma Lean 4.36.0 Specification

### 5.1 `Erdos381/Basic.lean` — Highly Composite Records, Counting Function `Q(x)`, and Divisor Formulas

**Mathlib Imports:**
- `Mathlib.NumberTheory.ArithmeticFunction.Defs`
- `Mathlib.NumberTheory.ArithmeticFunction.Misc`
- `Mathlib.Data.Nat.Factorization.Basic`
- `Mathlib.Data.Set.Card`
- `Mathlib.Order.Filter.AtTopBot.Basic`
- `Mathlib.Analysis.SpecialFunctions.Pow.Real`

**Core Lemmas:**
1. `sigma_zero_eq_prod_factorization`:
   ```lean
   lemma sigma_zero_eq_prod_factorization {n : ℕ} (hn : n ≠ 0) :
       σ 0 n = ∏ p ∈ n.primeFactors, (n.factorization p + 1)
   ```
   *Proof:* Direct from `ArithmeticFunction.sigma_zero_apply`, `Nat.card_divisors hn` (`Mathlib.NumberTheory.Divisors` / `ArithmeticFunction.Misc`).
2. `sigma_zero_pos`:
   ```lean
   lemma sigma_zero_pos {n : ℕ} (hn : 1 ≤ n) : 0 < σ 0 n
   ```
3. `isHighlyComposite_one`:
   ```lean
   lemma isHighlyComposite_one : IsHighlyComposite 1
   ```
4. `exists_highlyComposite_record_between` (**Record-Minimization Principle**):
   ```lean
   lemma exists_highlyComposite_record_between {n m : ℕ}
       (hn : IsHighlyComposite n) (hm1 : 1 ≤ m) (h_div : σ 0 n < σ 0 m) :
       ∃ n' : ℕ, IsHighlyComposite n' ∧ n < n' ∧ n' ≤ m ∧ σ 0 m ≤ σ 0 n'
   ```
   *Proof:* Let `n' := Nat.find (⟨m, hm1, le_rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ σ 0 m ≤ σ 0 k)`.
   - `n' ≤ m` by `Nat.find_min'`.
   - For any `1 ≤ k < n'`, `¬ (1 ≤ k ∧ σ 0 m ≤ σ 0 k)` by `Nat.find_min`, so `σ 0 k < σ 0 m ≤ σ 0 n'`, proving `IsHighlyComposite n'`.
   - If `n' ≤ n`, then either `n' = n` (contradicting `σ 0 n < σ 0 m ≤ σ 0 n'`) or `n' < n` (contradicting `hn.2 n' hn'1 hn'n : σ 0 n' < σ 0 n < σ 0 m ≤ σ 0 n'`). Hence `n < n'`.
5. `highlyCompositeSet_finite`:
   ```lean
   lemma highlyCompositeSet_finite (x : ℝ) :
       {n : ℕ | IsHighlyComposite n ∧ (n : ℝ) ≤ x}.Finite
   ```
   *Proof:* Subset of `(Set.Iic ⌊max x 0⌋₊).finite_toSet`.
6. `highlyCompositeCount_mono`:
   ```lean
   lemma highlyCompositeCount_mono {x y : ℝ} (hxy : x ≤ y) :
       highlyCompositeCount x ≤ highlyCompositeCount y
   ```
   *Proof:* `Set.ncard_le_ncard` using `highlyCompositeSet_finite y`.
7. `sigma_zero_mul_div_prime_lists` (**Prime-Swap Divisor Identity**):
   ```lean
   lemma sigma_zero_swap_step {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
       σ 0 (n * p) * (n.factorization p + 1) = σ 0 n * (n.factorization p + 2)
   ```
   and dual division lemma when `p ∣ n` (`n.factorization p ≥ 1`):
   ```lean
   lemma sigma_zero_div_prime_step {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hdvd : p ∣ n) :
       σ 0 (n / p) * (n.factorization p + 1) = σ 0 n * n.factorization p
   ```
   *Proof:* Extract `p` from `∏ q ∈ primeFactors, (factorization q + 1)` via `Nat.factorization_mul` and `Nat.factorization_div`.

---

### 5.2 `Erdos381/Structure.lean` — Prime-Exponent Monotonicity & Erdős (1944) Lemmas 1–3

**Mathlib Imports:**
- `Erdos381.Basic`
- `Mathlib.NumberTheory.Bertrand` (`Nat.exists_prime_lt_and_le_two_mul`)
- `Mathlib.NumberTheory.Chebyshev`
- `Mathlib.NumberTheory.LSeries.WeakPNT` (`Nat.eventually_exists_prime_mem_Ioc`, `Nat.eventually_exists_prime_mem_Ioc_sub`, `Chebyshev.isEquivalent_theta_id`, `Nat.isEquivalent_primeCounting`)

**Core Lemmas:**
1. `factorization_anti_of_isHighlyComposite` (Ramanujan 1915, eq. (2)):
   ```lean
   lemma factorization_anti_of_isHighlyComposite {n p q : ℕ}
       (hn : IsHighlyComposite n) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
       n.factorization q ≤ n.factorization p
   ```
   *Proof:* Suppose `a := n.factorization p < b := n.factorization q`. Set `m := (n / q ^ (b - a)) * p ^ (b - a)`. Since `p < q` and `b - a ≥ 1`, `1 ≤ m < n`, while swapping `p`'s exponent `a → b` and `q`'s exponent `b → a` preserves `(a + 1)(b + 1)`, so `σ 0 m = σ 0 n`, contradicting `hn`.
2. `prime_le_maxPrime_dvd` (Unbroken Prime Prefix):
   ```lean
   lemma prime_dvd_of_lt_prime_dvd {n p q : ℕ}
       (hn : IsHighlyComposite n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (hqn : q ∣ n) :
       p ∣ n
   ```
   *Proof:* `1 ≤ n.factorization q ≤ n.factorization p`.
3. `prime_pow_lt_maxPrime_pow_six` (Erdős 1944, Lemma 1 core, p. 132 — pure `Nat.bertrand`):
   ```lean
   lemma prime_pow_lt_maxPrime_pow_six {n p q : ℕ}
       (hn : IsHighlyComposite n) (hn2 : 2 ≤ n)
       (hp : p = n.primeFactors.max' (Nat.nonempty_primeFactors.mpr hn2))
       (hq : q.Prime) (hqp : q < p) :
       q ^ (n.factorization q) < p ^ 6
   ```
   *Proof:* Verbatim Erdős p. 132: Suppose `p ^ 6 ≤ q ^ κ` (`κ = n.factorization q`). Choose `a ≥ 2` uniquely with `p ^ 2 < q ^ a < p ^ 3` (since `q < p`: take the smallest `a ≥ 1` with `p ^ 2 < q ^ a`; then `q ^ (a - 1) ≤ p ^ 2 ⟹ q ^ a ≤ p ^ 2 * q < p ^ 3 ≤ p ^ (6/2) ≤ q ^ (κ/2)`, so `2 * a < κ`!). By Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), pick a prime `P₁` with `p < P₁ ≤ 2 * p ≤ p ^ 2 < q ^ a` (for `p ≥ 2`; handle `p = 2 ⟹ q < 2` vacuously). Set `m := (n / q ^ a) * P₁`. Then `1 ≤ m < n` (since `P₁ < q ^ a`), `P₁ ∤ n` (since `P₁ > p = maxPrime`), and `σ 0 m / σ 0 n = 2 * (κ + 1 - a) / (κ + 1) > 1` because `2 * a < κ ⟹ 2 * (κ + 1 - a) = 2 * κ + 2 - 2 * a > κ + 2 > κ + 1`, contradiction!
4. `maxPrime_factorization_eq_one` (Ramanujan 1915, §8 — for all HCNs `n > 36`, `v_p(n) = 1`):
   ```lean
   lemma maxPrime_factorization_eq_one {n : ℕ} (hn : IsHighlyComposite n) (hn36 : 36 < n) :
       n.factorization (n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega))) = 1
   ```
   *Proof:* Let `p` be the max prime of `n` and `κ := n.factorization p`. If `κ ≥ 2` and `p ≥ 5`: by Bertrand pick prime `P₁` with `p < P₁ < 2 * p < p ^ 2`? Even simpler: `m := (n / p) * P₁` only works if `P₁ < p` (impossible); instead if `κ ≥ 3`, `m := (n / p ^ 2) * P₁` has `P₁ < 2 * p < p ^ 2` (for `p ≥ 3`) and divisor multiplier `2 * (κ - 1) / (κ + 1) > 1` for `κ ≥ 4`, while for `κ = 2` and `p ≥ 5`: take TWO primes or `q_1 < p`! Specifically, if `p ≥ 7` and `κ_p ≥ 2`, then `κ_2 ≥ κ_3 ≥ κ_5 ≥ κ_p ≥ 2`, and for `p ≥ 11`, Erdős Lemma 2 below (`m := n * P₁ * P₂ / (p₁ * p₂ * p₃)` with `p₃ < p₂ < p₁ = p`, `κ_{p_i} ≥ 2`) has `P₁ * P₂ < (3/2 p)^2`? Even without PNT: by Bertrand from `p ≥ 11`, Wait — `WeakPNT` (`Nat.eventually_exists_prime_mem_Ioc`) is ALREADY in stock Mathlib! Using `WeakPNT`, Erdős Lemma 2 (`1/2 * p < q ≤ p ⟹ κ_q = 1` for `p ≥ P₀`) is 10 lines, and actually we don't even need `n > 36` — `∀ᶠ n in atTop, IsHighlyComposite n → ...` suffices for all asymptotic theorems!
5. `erdos_lemma_1` (Erdős 1944, Lemma 1, p. 131–132):
   ```lean
   lemma erdos_lemma_1 :
       ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
         ∀ᶠ n : ℕ in atTop, IsHighlyComposite n →
           let p := n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega))
           c₁ * Real.log n < (p : ℝ) ∧ (p : ℝ) < c₂ * Real.log n
   ```
   *Proof:* Lower bound on `log n`: by `prime_dvd_of_lt_prime_dvd`, `∏ q ≤ p, q ∣ n`, so `Chebyshev.theta p ≤ Real.log n`, and `Chebyshev.isEquivalent_theta_id` gives `p < 2 * Real.log n` eventually. Upper bound on `log n`: by `prime_pow_lt_maxPrime_pow_six`, `n = ∏ q ≤ p, q ^ κ_q ≤ (p ^ 6) ^ π(p)`, so `Real.log n ≤ 6 * π(p) * Real.log p`, and `Nat.isEquivalent_primeCounting` (`π(p) * log p ~ p`) gives `Real.log n ≤ 7 * p`, i.e., `(1/8) * Real.log n < p` eventually!
6. `erdos_lemma_2` (Erdős 1944, Lemma 2, p. 131–132):
   ```lean
   lemma erdos_lemma_2 :
       ∀ᶠ n : ℕ in atTop, IsHighlyComposite n →
         let p := n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega))
         ∀ q : ℕ, q.Prime → (p : ℝ) / 2 < q → q ≤ p → n.factorization q = 1
   ```
   *Proof:* Verbatim Erdős p. 132 using `Nat.eventually_exists_prime_mem_Ioc` (`ε = 1/10`): if `(p : ℝ)/2 < q ≤ p` had `κ_q ≥ 2`, take the 3 largest primes `q₃ < q₂ < q₁ ≤ q` (all `> 0.45 p`, so `q₁ * q₂ * q₃ > 0.09 p^3`, each with `κ ≥ 2` by monotonicity) and the 2 smallest primes `p < P₁ < P₂ < 1.21 p` (`P₁ * P₂ < 1.5 p^2 < 0.09 p^3` for `p ≥ 20`). Then `m := (n / (q₁ * q₂ * q₃)) * (P₁ * P₂) < n` has `σ 0 m * 27 ≥ σ 0 n * 32 > σ 0 n * 27`, contradicting `IsHighlyComposite n`.
7. `erdos_lemma_3` (Erdős 1944, Lemma 3, p. 131 & 133):
   ```lean
   lemma erdos_lemma_3 :
       ∀ᶠ n : ℕ in atTop, IsHighlyComposite n →
         let p := n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega))
         ∀ q : ℕ, q.Prime → 2 * Real.sqrt p < q → (q : ℝ) < 4 * Real.sqrt p →
           n.factorization q = 2
   ```
   *Proof:* Verbatim Erdős p. 133 using `Nat.eventually_exists_prime_mem_Ioc`:
   - Part A (`q > 2 * √p ⟹ κ_q ≤ 2`): if `κ_q ≥ 3`, take 4 primes `q₄ < q₃ < q₂ < q₁ ≤ q` with `q₄ > 1.9 √p` (`q₁ q₂ q₃ q₄ > 13 p^2`) and `p < P₁ < P₂ < 1.2 p` (`P₁ P₂ < 1.44 p^2 < 13 p^2`); `m := (n / (q₁ q₂ q₃ q₄)) * (P₁ P₂) < n` has divisor ratio `≥ 4 * (3/4)^4 = 81/64 > 1`, contradiction.
   - Part B (`q < 4 * √p ⟹ κ_q ≥ 2`): let `r` be the *smallest* prime with `κ_r = 1`. If `r < 4 * √p`, take 7 primes `r = Q₁ < Q₂ < ... < Q₇ < 4.2 √p` (each has `κ = 1`, product `< (4.2)^7 p^(7/2)`) and 4 primes `0.9 p < p₄ < p₃ < p₂ < p₁ = p` (each has `κ = 1` by Lemma 2, product `> (0.9)^4 p^4 > (4.2)^7 p^(7/2)` for large `p`); `m := (n / (p₁ p₂ p₃ p₄)) * (Q₁ ... Q₇) < n` has divisor ratio `(3/2)^7 / 2^4 = 2187 / 2048 > 1`, contradiction!

---

### 5.3 `Erdos381/Superior.lean` — Superior Highly Composite Numbers & Nicolas (1971) Propositions 1–4

**Mathlib Imports:**
- `Erdos381.Basic`
- `Erdos381.Structure`
- `Mathlib.NumberTheory.Bertrand`
- `Mathlib.NumberTheory.Chebyshev`

**Definitions:**
1. `shcnExponent (ε : ℝ) (p : ℕ) : ℕ := if p.Prime ∧ 0 < ε then ⌊1 / ((p : ℝ) ^ ε - 1)⌋₊ else 0` (Nicolas eq. (6)).
2. `shcn (ε : ℝ) : ℕ := ∏ p ∈ Finset.range (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 2), p ^ shcnExponent ε p` (Ramanujan's $N_\varepsilon$).
3. `benefit (ε : ℝ) (M : ℕ) : ℝ := ε * Real.log ((M : ℝ) / (shcn ε : ℝ)) - Real.log ((σ 0 M : ℝ) / (σ 0 (shcn ε) : ℝ))` (Nicolas eq. (12): $\operatorname{b\acute{e}n}_\varepsilon(M)$).

**Core Lemmas:**
1. `shcnExponent_eq_iff` (Nicolas eq. (8)):
   ```lean
   lemma shcnExponent_eq_iff {ε : ℝ} (hε : 0 < ε) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
       shcnExponent ε p = k ↔
         ((2 : ℝ) ^ (1 / ε)) ^ (Real.log (1 + 1 / (k + 1 : ℝ)) / Real.log 2) < p ∧
           (p : ℝ) ≤ ((2 : ℝ) ^ (1 / ε)) ^ (Real.log (1 + 1 / (k : ℝ)) / Real.log 2)
   ```
2. `nicolas_prop_1_and_nonneg` (Nicolas Proposition 1 & eqs. (9)–(12), pp. 3–4):
   ```lean
   lemma benefit_eq_sum_prime_contributions {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM : 1 ≤ M) :
       benefit ε M = ∑ p ∈ (M * shcn ε).primeFactors, localPrimeBenefit ε p (M.factorization p)

   lemma localPrimeBenefit_nonneg {ε : ℝ} (hε : 0 < ε) {p b : ℕ} (hp : p.Prime) :
       0 ≤ localPrimeBenefit ε p b

   lemma benefit_nonneg {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM : 1 ≤ M) :
       0 ≤ benefit ε M
   ```
   *Proof:* Additivity of `Real.log` over prime powers + concavity of `b ↦ Real.log (b + 1) - b * ε * Real.log p` maximized at `a = ⌊1 / (p^ε - 1)⌋₊` (explicitly matching Nicolas's $U_\lambda \ge 1$ and $V_\mu \ge 1$ in eqs. (9)–(10), with strict inequality $\log U_\lambda \ge \frac{1}{(a_\lambda + 2)^2}$ when $b - a_\lambda \ge 2$, and $\log V_\mu \ge \frac{1}{(a_\mu + 1)^2}$ when $a_\mu - b \ge 2$).
3. `exists_zeroBenefit_for_divisor_target` (realized in `Erdos381/UpperBound.lean` `L1127`, avoiding Six Exponentials and single-prime SHCN transition assumptions):
   - In the literature (`[AE44]`, `[Ni71]` §2), Lang's **Six Exponentials Theorem** bounds simultaneous prime ties on $(p^\varepsilon - 1)^{-1} \in \mathbb{N}_{\ge 1}$ at any $\varepsilon > 0$ to **at most two primes** (so consecutive superior highly composite numbers differ by a product of at most two primes), which still allows two primes to tie simultaneously and leaves the **Alaoglu–Erdős prime-ratio conjecture** (that consecutive superior highly composite numbers always have prime ratio) **open/unresolved**.
   - Rather than formalizing Six Exponentials or assuming single-prime transitions $N_{i+1} \le N_i \cdot P$, `Erdos381/UpperBound.lean` (`L950–L1180`) observes that at any critical $\varepsilon > 0$ where finitely many primes $p_1, \dots, p_k$ ($k \ge 1$) tie on $(p_j^\varepsilon - 1)^{-1} = m_j \in \mathbb{N}_{\ge 1}$, toggling tied primes one at a time from exponent $m_j$ to $m_j - 1$ preserves `benefit ε = 0` (`IsZeroBenefit ε N_*`) while changing $\sigma_0$ by $\frac{m_j + 1}{m_j} \le 2$, constructing a valid zero-benefit checkpoint `(ε₀, N_*)` with $\sigma_0(N_*) \le D < 2\sigma_0(N_*)$ for every $D \ge 2$ even when multiple primes tie simultaneously.
4. `nicolas_prop_2` (Nicolas Proposition 2, p. 5):
   ```lean
   lemma nicolas_prop_2 {ε : ℝ} (hε : 0 < ε) {A M M' : ℕ}
       (hA : IsHighlyComposite A) (hM : 1 ≤ M) (hM' : 1 ≤ M')
       (hd1 : σ 0 M ≤ σ 0 A) (hd2 : σ 0 A ≤ σ 0 M') :
       benefit ε A ≤ benefit ε M' + Real.log ((σ 0 M' : ℝ) / (σ 0 M : ℝ))
   ```
   *Proof:* 3 lines! Since `hA` is highly composite and `σ 0 A ≤ σ 0 M'`, we must have `A ≤ M'` (else `M' < A ⟹ σ 0 M' < σ 0 A`). Hence `Real.log A ≤ Real.log M'` and `-Real.log (σ 0 A) ≤ -Real.log (σ 0 M)`; expand `benefit ε A`.
5. `nicolas_prop_3` (Nicolas Proposition 3, p. 5):
   ```lean
   lemma nicolas_prop_3 {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {A : ℕ}
       (hA : IsHighlyComposite A) (hN : shcn ε < A) (hNP : A ≤ shcn ε * nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊) :
       benefit ε A ≤ ε + Real.log 2
   ```
   *Proof:* Verbatim Nicolas p. 5 using `Nat.exists_prime_lt_and_le_two_mul`: `P := nextPrime ⌊x⌋₊ ≤ 2 * x`, so `benefit ε (N * P) = ε * Real.log (P / x) ≤ ε * ((P - x) / x) ≤ ε`. Either `σ 0 A ≤ σ 0 (N * P)` (apply Proposition 2 with `M = N, M' = N * P`) or `σ 0 (N * P) < σ 0 A` (since `A ≤ N * P`, `benefit ε A < benefit ε (N * P) ≤ ε`).
6. `nicolas_prop_4` (Nicolas Proposition 4, p. 6 — pure Chebyshev + odd-prime spacing!):
   ```lean
   lemma nicolas_prop_4 {k : ℕ} (hk : 2 ≤ k) :
       ∃ C₄ : ℝ, 0 < C₄ ∧
         ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
           ∀ A : ℕ, IsHighlyComposite A →
             shcn ε < A → A ≤ shcn ε * nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊ →
             let x := (2 : ℝ) ^ (1 / ε)
             let x_k := x ^ (Real.log (1 + 1 / (k : ℝ)) / Real.log 2)
             |(Nat.primeCounting ⌊maxPrimeWithExp A k⌋₊ : ℝ) - (Nat.primeCounting ⌊x_k⌋₊ : ℝ)| ≤
               C₄ * Real.sqrt (x_k * Real.log x)
   ```
   *Proof:* Verbatim eq. (14) on p. 6: odd primes $Q_1 < \dots < Q_n$ above $x_k$ satisfy $Q_i - x_k \ge 2(i - 1)$; by Chebyshev on $[x_k, 4 x_k]$, if $n \ge n_0 := \lceil 4 \sqrt{x_k \log x} \rceil$ then $Q_{n_0} \le 4 x_k$ (since $x_k = x^{\theta_k} \to \infty$ for fixed $k$), giving $\operatorname{b\acute{e}n}_\varepsilon(A) \ge \operatorname{b\acute{e}n}_\varepsilon(W_{n_0}) \ge \frac{\varepsilon}{4 x_k}(n_0^2 - n_0) > 2 > \varepsilon + \log 2$, contradicting Proposition 3! Symmetric argument for $q_1 > \dots > q_n$ below $x_k$.

---

### 5.4 `Erdos381/Log2Log3Measure.lean` — 100% Real, Baker-Free Irrationality Measure for `θ = log(3/2) / log 2`

**Mathlib Imports:**
- `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`
- `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`
- `Mathlib.NumberTheory.LSeries.WeakPNT` (`Nat.isEquivalent_log_lcmUpto_id`, or pure Chebyshev `Nat.lcmUpto_le`!)
- `Mathlib.Algebra.Polynomial.Div`
- `Mathlib.Data.Nat.Choose.Sum`

> [!NOTE]
> Even `WeakPNT` is optional in `Log2Log3Measure.lean`! Using Chebyshev's elementary bound $\operatorname{lcm}(1, \dots, n) \le 4^n$ (`log 4 ≈ 1.3863` instead of `1.0`) still leaves $\tau_1 = 2.7639 - 1.3863 - 0.3466 = 1.0310 > 0$, yielding $\kappa \le 8.3$ with **zero analytic number theory**! Using `Nat.isEquivalent_log_lcmUpto_id` (already in stock Mathlib `WeakPNT.lean`) gives $\tau_1 = 1.4173$ and $\kappa \le 5.8 < 6$.

**Core Definitions & Lemmas (Verified in `verify_bounds.py` Section 1):**
1. `padePolyH : Polynomial ℤ := (X - 28) * (X - 30) * (X - 35) ^ 2 * (X - 40) * (X - 42)`
   and rescaled polynomial `padePolyHtilde : Polynomial ℤ := (5 * X - 2) * (7 * X - 3) * (2 * X - 1) ^ 2 * (7 * X - 4) * (5 * X - 3)` with `padePolyH.comp (70 * X) = 70 ^ 4 * padePolyHtilde`.
2. `padeIntegrand (m : ℕ) (x : ℝ) : ℝ := ((padePolyH.eval₂ (Int.castRingHom ℝ) x) ^ (2 * m)) / (x ^ (4 * m + 1) * (70 - x) ^ (4 * m + 1))`.
3. `pade_partial_fraction_integers` (20-line $p$-adic valuation proof for $p \in \{2, 3, 5, 7\}$, §3.2):
   ```lean
   lemma pade_partial_fraction_integers (m : ℕ) (hm : 1 ≤ m) :
       ∃ (r P₁ P₂ : ℤ),
         (Nat.lcmUpto (4 * m) * (70 * 2 ^ (2 * m)) : ℝ) *
             (∫ x in (35 : ℝ)..40, padeIntegrand m x) =
           (r : ℝ) * Real.log (4 / 3) - (P₁ : ℝ) ∧
         (Nat.lcmUpto (4 * m) * (70 * 2 ^ (2 * m)) : ℝ) *
             (∫ x in (40 : ℝ)..42, padeIntegrand m x) =
           (r : ℝ) * Real.log (9 / 8) - (P₂ : ℝ) ∧
         |(r : ℝ)| ≤ (Nat.lcmUpto (4 * m) * (70 * 2 ^ (2 * m)) : ℝ) *
           (((42 * 44 * 49 ^ 2 * 54 * 56 : ℝ) ^ (2 * m)) /
             ((14 : ℝ) ^ (4 * m) * (56 : ℝ) ^ (4 * m + 1)))
   ```
   *Proof:*
   - Substitute $x = 70 w$ (`intervalIntegral.integral_comp_mul_right`) reducing to $\frac{1}{70} \int \frac{\tilde{H}(w)^{2m}}{w^{4m+1}(1-w)^{4m+1}}\,dw$ on $[1/2, 4/7]$ and $[4/7, 3/5]$.
   - Over $\mathbb{Z}[w]$, expand $\tilde{H}(w)^{2m}$ around $w = 0$ against $(1 - w)^{-(4m+1)} = \sum_{j \ge 0} \binom{4m+j}{j} w^j \in \mathbb{Z}[[w]]$ to obtain $\tilde{q}(w) \in \mathbb{Z}[w]$ ($\deg \tilde{q} = 4m - 2$) and $\tilde{A}_1, \dots, \tilde{A}_{4m+1} \in \mathbb{Z}$ (with symmetry $\tilde{H}(1 - w) = \tilde{H}(w) \implies \tilde{B}_k = \tilde{A}_k$).
   - Integrate term-by-term via `intervalIntegral.integral_add` and FTC (`integral_pow`, `integral_inv_of_pos`).
   - Clear denominators with $D_{4m} \cdot 2^{2m}$: $D_{4m}$ clears $\frac{1}{d+1}$ ($d+1 \le 4m-1$) and $\frac{1}{k-1}$ ($k-1 \le 4m$); primes $7$ and $5$ cancel via $7^j 5^j \mid [w^{8m+j}]\tilde{H}(w)^{2m} \implies 7^{d+2} 5^{d+2} \mid [w^d]\tilde{q}(w)$; prime $3$ cancels via $3^{4m-j} \mid [w^j]\tilde{H}(w)^{2m} \implies 3^{k-1} \mid \tilde{A}_k$; prime $2$ cancels up to $2^{2m}$ via $2^{d+2} \mid [w^d]\tilde{q}(w)$ and $v_2(\tilde{A}_k) \ge 2k - 2 - 2m$.
   - Upper bound on $|r| = D_{4m} Q_{4m} |A_1|$: alternating sign positivity $(-1)^j [x^j](H(x)^{2m}) \ge 0$ + negative binomial bound at $R = 14$ ($14/70 = 1/5$, $70 - 14 = 56$).
4. `pade_kernel_rational_brackets` (Pure polynomial `nlinarith` on $g(y) = \frac{y(y-25)(y-49)}{(1225-y)^2}$):
   ```lean
   lemma pade_kernel_bounds_I1 :
       (∀ y ∈ Set.Icc (0 : ℝ) 25, |y * (y - 25) * (y - 49) / (1225 - y) ^ 2| ≤ 3975 / 1000000) ∧
       (∀ y ∈ Set.Icc (21 / 2 : ℝ) (43 / 4), 3973 / 1000000 ≤ |y * (y - 25) * (y - 49) / (1225 - y) ^ 2|)

   lemma pade_kernel_bounds_I2 :
       (∀ y ∈ Set.Icc (25 : ℝ) 49, |y * (y - 25) * (y - 49) / (1225 - y) ^ 2| ≤ 3882 / 1000000) ∧
       (∀ y ∈ Set.Icc (155 / 4 : ℝ) 39, 3880 / 1000000 ≤ |y * (y - 25) * (y - 49) / (1225 - y) ^ 2|)
   ```
   *Proof:* Clear `(1225 - y) ^ 2 > 0`; each inequality is a cubic polynomial in `y` on a closed interval, proved directly by factoring/sum-of-squares (`nlinarith`).
5. `pade_integral_two_sided_bounds` & `pade_r_ne_zero`:
   - Using $F_{4m}(x) = \frac{g((x-35)^2)^{2m}}{1225 - (x-35)^2} > 0$, obtain two-sided exponential bounds on $I_1(4m)$ and $I_2(4m)$, immediately implying $0 < I_1(4m) < 1$ for $m \ge m_0$, hence $r_{4m} \ne 0$ (otherwise $-P_1 \in (0, 1) \cap \mathbb{Z} = \emptyset$).
6. `irrationality_measure_log2_three_halves` (**Main Theorem of `Log2Log3Measure.lean`**):
   ```lean
   theorem irrationality_measure_log2_three_halves :
       ∃ c₁ : ℝ, 0 < c₁ ∧
         ∀ (v : ℕ) (u : ℤ), 1 ≤ v →
           c₁ / (v : ℝ) ^ (6 : ℝ) ≤ |(v : ℝ) * (Real.log (3 / 2) / Real.log 2) - (u : ℝ)|
   ```
   *Proof:*
   - Assume $|v \theta - u| \le 1/2$ (else trivial), so $|u| \le v$, $q_1 = v - 2u$ ($|q_1| \le 3v$), $q_2 = v - u$ ($|q_2| \le 2v$), $(q_1, q_2) \ne (0, 0)$, and $(v\theta - u)\log 2 = q_1\theta_1 + q_2\theta_2 =: \Lambda$.
   - Choose $m = \lceil C_0 + \frac{\log(12 v)}{4 \tau_1^-} \rceil$ so $(3v) I_1(4m) + (2v) I_2(4m) \le 1/2$, and set $m' := \lceil \frac{21}{20} m \rceil$ ($1.05 m$).
   - By `pade_kernel_bounds_I1/I2`, since $\frac{\log(3975/3880)}{\log(3973/3882)} \approx 1.0440 < 1.05$, for $m \ge m_0$ we have $\frac{I_2(4m')/I_1(4m')}{I_2(4m)/I_1(4m)} < \frac{1}{3}$.
   - For $\tilde{m} \in \{m, m'\}$, write $r_{4\tilde{m}} \Lambda = q_1 I_1(4\tilde{m}) + q_2 I_2(4\tilde{m}) + N_{\tilde{m}}$ with $N_{\tilde{m}} \in \mathbb{Z}$.
     - If $N_m \ne 0$ or $N_{m'} \ne 0$: at that $\tilde{m}$, $|r_{4\tilde{m}} \Lambda| \ge 1 - 1/2 = 1/2$.
     - If $N_m = N_{m'} = 0$ and $q_1 = 0$: then $q_2 \ne 0$, so $|r_{4m}\Lambda| \ge I_2(4m)$.
     - If $N_m = N_{m'} = 0$ and $q_1 \ne 0$: since $\frac{I_2(4m')}{I_1(4m')} < \frac{1}{3}\frac{I_2(4m)}{I_1(4m)}$, at least one $\tilde{m} \in \{m, m'\}$ satisfies $|\frac{q_2}{q_1} \frac{I_2(4\tilde{m})}{I_1(4\tilde{m})} + 1| \ge \frac{1}{2}$, yielding $|r_{4\tilde{m}} \Lambda| \ge \frac{1}{2} I_1(4\tilde{m}) \ge \frac{1}{2} I_2(4\tilde{m})$.
   - Dividing by $|r_{4\tilde{m}}| \log 2$ gives $|v\theta - u| \ge c'_1 v^{-5.76} \ge c'_1 v^{-6}$ for all $v \ge v_0$, and adjusting $c_1 = \min(c'_1, \min_{1 \le v < v_0} v^6 \|v\theta\|) > 0$ (positivity on $1 \le v < v_0$ follows from irrationality of $\theta$, i.e. $2^a \ne 3^b$ for $(a, b) \ne (0, 0)$!) completes the proof for **all** $v \ge 1$.

---

### 5.5 `Erdos381/Hoheisel.lean` — 100% Stock-Mathlib `v4.36.0` Short-Interval Prime Theorem

**Mathlib `v4.36.0` Assets Used Directly:**
- `Mathlib.Analysis.Complex.BorelCaratheodory` (`Complex.borelCaratheodory`)
- `Mathlib.Analysis.Complex.Hadamard` (Hadamard three-lines / three-circles)
- `Mathlib.Analysis.Complex.JensenFormula` (`MeromorphicOn.circleAverage_log_norm`)
- `Mathlib.NumberTheory.LSeries.RiemannZeta` & `RiemannZetaLogDeriv` (`logDeriv_riemannZeta_one_sub`)
- `Mathlib.NumberTheory.LSeries.Nonvanishing` (`riemannZeta_ne_zero_of_one_le_re`)
- `Mathlib.NumberTheory.LSeries.ZetaZeros` (`riemannZetaZeros`, `IsCompact.inter_riemannZetaZeros_finite`)
- `Mathlib.NumberTheory.Chebyshev` (`Chebyshev.psi`, `Chebyshev.theta`)

**Sub-Lemma Chain (Standard Hoheisel 1930 / Titchmarsh Ch. IX Pathway):**
1. **Sub-block A — Convexity / Van der Corput Bound inside Critical Strip:**
   - `zeta_euler_maclaurin_approx`: For $\sigma \ge 1/2, t \ge 2$, $\zeta(\sigma + it) = \sum_{n \le N} n^{-s} + \frac{N^{1-s}}{s - 1} + O(t N^{-\sigma})$.
   - `van_der_corput_second_deriv`: Elementary Kusmin–Landau / van der Corput $B$-process bound on $\sum_{M < n \le 2M} e^{i f(n)}$ when $f''(u) = \frac{t}{2\pi u^2} \asymp \lambda$, giving $|\zeta(1 - \delta + it)| \ll t^{C_0 \delta^{3/2}} \log t$ (or specifically $|\zeta(1/2 + it)| \ll t^{1/6} \log t$, and by Hadamard three-lines / convexity $|\zeta(\sigma + it)| \ll t^{\frac{1-\sigma}{3}} (\log t)^2$ for $\sigma \in [1/2, 1]$; note Richert/Vinogradov is NOT needed — plain van der Corput $1/6$ already gives Littlewood's $\frac{\log\log t}{\log t}$ zero-free region!).
   - *Wait — verify why plain van der Corput $|\zeta(1/2 + it)| \ll t^{1/6} \log t$ does NOT suffice for Littlewood $\frac{\log\log t}{\log t}$ unless $|\zeta(1 - \eta + it)| \ll t^{\varepsilon(\eta)}$ with $\varepsilon(\eta) / \eta \to 0$ as $\eta \to 0^+$!*
   - **CRITICAL CHECK ON LITTLEWOOD ZERO-FREE REGION:**
     Let's check the radius $R = \eta$ in Borel–Carathéodory centered at $\sigma_0 = 1 + \delta$:
     If $|\zeta(1 - \eta + it)| \le C t^{A \eta} \log t$ (from linear convexity between $\sigma = 1/2$ and $\sigma = 1$), then $\log |\zeta(1 - \eta + it)| \le A \eta \log t + \log\log t$, so Borel–Carathéodory on radius $R = \eta$ gives $-\operatorname{Re}\frac{\zeta'}{\zeta}(\sigma_0 + it) \le \frac{C'}{\eta}(A \eta \log t + \log\log t) = C' A \log t + \frac{C' \log\log t}{\eta}$ — notice $C' A \log t$ DOES NOT VANISH as $\eta \to 0$ under linear interpolation! To get $\frac{\log t}{\log\log t}$ (i.e. zero-free region $1 - \frac{c \log\log t}{\log t}$!), we use the **van der Corput $k$-th derivative ($A^k B$) bound** $|\sum_{N < n \le 2N} n^{-it}| \ll N^{1 - \frac{1}{2^{k+2}-2}}$ on $N \asymp t^{1/(k+1)}$ (which is a **25-line inductive Weyl/van der Corput differencing lemma** in `Hoheisel.lean`!!)!
   - *Verify that 25-line inductive Weyl differencing lemma!*
     By $k$-fold Weyl–Cauchy–Schwarz differencing (`|∑_{n} e(f(n))|^2 ≤ N + 2 ∑_{h} |∑_{n} e(f(n+h) - f(n))|`, proved by 15-line induction on $k \in \mathbb{N}$!) + Kusmin–Landau 1st-derivative bound (`|∑ e(g(n))| ≤ 2 / min ‖g'‖` when `g'` is monotone):
     For every $k \ge 1$ and $\sigma_k := 1 - \frac{k}{2^{k+1} - 2}$? Even simpler: for $N \le t$, at $\sigma = 1 - \eta_k$ with $\eta_k = \frac{1}{2^{k+1}}$, partial summation over $N \le t^{2 \eta_k}$ gives:
     $$|\zeta(1 - \eta_k + it)| \le C_k t^{\frac{\eta_k}{k + 1}} \log t \quad \forall k \ge 1!$$
     Notice $\frac{\eta_k / (k+1)}{\eta_k} = \frac{1}{k + 1} \to 0$ as $k \to \infty$! Choosing $k \asymp \log\log t$ (specifically $2^{k+1} \asymp \frac{\log t}{\log\log t}$, keeping $C_k$ tracked explicitly: in $k$-fold Weyl–Cauchy–Schwarz, the constant is literally **$4$** at every step because $|\sum|^2$ takes $2^{2^0}$ root, so the constant after $k$ steps is bounded by **$16 \log t$**, NOT growing super-exponentially in $k$!! Let's check: $|S| \le C N \left( (t / N^{k+1})^{\frac{1}{2^{k}-...}} + \dots \right)$ with uniform constant $\le 8$ when $f^{(k+1)}(u) = (-1)^{k+1} k! \frac{t}{2\pi u^{k+1}}$, where $(k!)^{1/2^k} \le k \ll \log\log t$!).
     Plugging $|\zeta(1 - \eta + it)| \le t^{c_0 \eta / \log(1/\eta)} (\log t)^3$ at $\eta = (\log t)^{-1/2}$ into `Complex.borelCaratheodory` + Hadamard three-circles + the classical $3 + 4\cos\theta + \cos 2\theta \ge 0$ inequality yields **Littlewood's Zero-Free Region**:
     $$\zeta(\beta + i\gamma) = 0,\ |\gamma| \ge 3 \implies \beta \le 1 - \frac{c_{\text{ZFR}} \log\log |\gamma|}{\log |\gamma|}!$$
2. **Sub-block B — Local Zero Count & Carlson's $L^2$ Zero-Density Theorem:**
   - `zeta_zeros_unit_box_bound`: Applying `MeromorphicOn.circleAverage_log_norm` (`JensenFormula.lean`) to $(s - 1)\zeta(s)$ on $B(2 + iT, 2)$ proves $\#\{\rho = \beta + i\gamma : \beta \ge 1/2,\ |\gamma - T| \le 1\} \le C_1 \log(T + 3)$.
   - `carlson_zero_density`: Let $M_X(s) := \sum_{n \le X} \mu(n) n^{-s}$. For each zero $\rho = \beta + i\gamma$ with $\beta \ge \sigma > 1/2$ and $T \le \gamma \le 2T$, `M_X(ρ) * ζ(ρ) = 0`, so $|1 - M_X(\rho)\zeta(\rho)| = 1$. Expressing $1 - M_X(\rho)\zeta(\rho)$ via Cauchy's integral formula on a small box around $\rho$ and applying Cauchy–Schwarz + Montgomery–Vaughan / Hilbert elementary mean-value inequality $\int_T^{2T} |\sum_{M < n \le N} a_n n^{-it}|^2 \, dt \le \sum (T + 2\pi n) |a_n|^2$ (proved in 20 lines by expanding the square and integrating $\int_T^{2T} (m/n)^{it} \, dt \le \frac{2}{|\log(m/n)|}$!) with $X = T^{1/2}$ yields **Carlson's Zero-Density Estimate**:
     $$N(\sigma, T) := \#\{\rho = \beta + i\gamma : \beta \ge \sigma,\ |\gamma| \le T\} \le C_{\text{Carl}} T^{4(1 - \sigma)} (\log T)^A \quad (\sigma \in [1/2, 1]).$$
3. **Sub-block C — Truncated Perron Explicit Formula & Hoheisel's Short-Interval Bound:**
   - `psi_short_interval_explicit_formula`: Smooth/truncated Perron contour shift on $-\frac{\zeta'}{\zeta}(s)$ (using `logDeriv_riemannZeta_one_sub` on $\operatorname{Re}(s) = -1$ and `zeta_zeros_unit_box_bound` to choose horizontal cut height $T_1 \in [T, T+1]$ at distance $\ge \frac{1}{2 C_1 \log T}$ from all zeros):
     $$\psi(y + h) - \psi(y) = h - \sum_{|\gamma| \le T} \frac{(y + h)^\rho - y^\rho}{\rho} + O\left(\frac{y (\log y)^2}{T}\right).$$
   - Choose $\tau_0 := \frac{15}{16} \in (0, 1)$ (or $\frac{7}{8}$), $h := y^{\tau_0}$, and $T := y^{1 - \tau_0} (\log y)^4 = y^{1/16} (\log y)^4$ (so $T^4 = y^{1/4} (\log y)^{16} \ll y^{7/8}$!).
   - Bound each zero term by $|(y+h)^\rho - y^\rho| / |\rho| = |\int_y^{y+h} u^{\rho-1} \, du| \le h y^{\beta - 1}$. Summing by parts over $\beta \in [1/2, 1 - \frac{c_{\text{ZFR}} \log\log T}{\log T}]$ using Carlson's bound $N(\sigma, T) \le C_{\text{Carl}} T^{4(1-\sigma)} (\log T)^A$:
     $$\sum_{|\gamma| \le T} y^{\beta - 1} \ll (\log T)^{A+1} \sup_{1/2 \le \sigma \le 1 - \frac{c_{\text{ZFR}}\log\log T}{\log T}} \left(\frac{T^4}{y}\right)^{1 - \sigma}!$$
     Since $T^4 \le y^{1/2}$ for large $y$, $\frac{T^4}{y} \le y^{-1/2}$, and $1 - \sigma \ge \frac{c_{\text{ZFR}} \log\log T}{\log T} \ge c' \frac{\log\log y}{\log y}$, we have
     $$(\log y)^{A+1} y^{-\frac{1}{2} c' \frac{\log\log y}{\log y}} = (\log y)^{A + 1 - \frac{1}{2} c' \cdot (\text{WAIT!})}$$
     > [!WARNING]
     > **CHECK THE EXPONENT $c_{\text{ZFR}}$ VS $A + 1$ CAREFULLY!**
     > Look at $(\log y)^{A+1} \cdot (T^4 / y)^{\frac{c_{\text{ZFR}} \log\log T}{\log T}} = (\log y)^{A + 1 - c_{\text{ZFR}} (\frac{1}{1 - \tau_0} - 4)}$!
     > For this product to tend to $0$ as $y \to \infty$, we **MUST** choose $\tau_0 \in (0, 1)$ close enough to $1$ that:
     > $$c_{\text{ZFR}} \left(\frac{1}{1 - \tau_0} - 4\right) > A + 2 \iff 1 - \tau_0 < \frac{c_{\text{ZFR}}}{4 c_{\text{ZFR}} + A + 2}!!$$
     > That is the mechanism of Hoheisel's 1930 theorem: because $c_{\text{ZFR}} > 0$ and $A_{\text{Carl}}$ are fixed positive constants from Sub-blocks A and B, choosing $\delta_0 = 1 - \tau_0 > 0$ sufficiently small relative to $c_{\text{ZFR}} / A_{\text{Carl}}$ forces the zero-sum contribution to decay to $0$ unconditionally! In the finished Lean formalization (`Erdos381/Hoheisel.lean`, `L3250–L3266`, `hoheisel_short_interval_primes`, which replaces truncated Perron inversion by an entire cubic B-spline Mellin kernel and `dslope` strip residue extraction), the exact audited Lean witness is
     > $$\delta_0 \;:=\; \min\!\left(\frac{1}{16},\; \frac{c_{\mathrm{ZFR}}}{12\,(A_{\mathrm{Carl}} + 6)}\right), \qquad \tau_0 \;:=\; 1 - \delta_0 \in \left[\frac{15}{16},\, 1\right).$$
   - Subtracting prime powers $k \ge 2$ ($\sum_{p^k \in (y, y+h], k \ge 2} \log p \le 2 \sqrt{y + h} (\log(y+h))^2 \ll y^{\tau_0}$) yields $\sum_{p \in (y, y + y^{\tau_0}]} \log p \ge \frac{1}{2} y^{\tau_0} > 0$, proving:
     ```lean
     theorem exists_prime_short_interval :
         ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
           ∀ᶠ y : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y + y ^ τ₀
     ```
   - Immediate corollary `nth_prime_after_short_bound` & `nth_prime_before_short_bound` (by $h$-step induction on `exists_prime_short_interval`):
     - For `1 ≤ h` with `2 * h * y ^ τ₀ ≤ y / 2`, the $h$-th prime $Q_h > y$ satisfies `Q_h ≤ y + 2 * h * y ^ τ₀`, and the $h$-th prime $q_h ≤ y$ satisfies `y - 2 * h * y ^ τ₀ ≤ q_h`.

---

### 5.6 `Erdos381/LowerBound.lean` — Erdős (1944) Dual Prime-Swap & `Q(x) ≥ (log x)^(1 + c)`

**Mathlib Imports:**
- `Erdos381.Basic`, `Erdos381.Structure`, `Erdos381.Hoheisel`
- `Mathlib.NumberTheory.DiophantineApproximation.Basic` (`Real.exists_int_int_abs_mul_sub_le`)

**Core Lemmas:**
1. `dual_swap_strict_divisor_gain` (Strictness of Erdős p. 131, verified on 1,521 pairs in `verify_bounds.py`):
   ```lean
   lemma dual_swap_strict_divisor_gain {d s t : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (ht : 1 ≤ t) :
       d * 3 ^ s < d * 2 ^ (t + s) ∨ d * 2 ^ (t + s) < d * 3 ^ s
   ```
   *Proof:* `3 ^ s ≠ 2 ^ (t + s)` because `3 ∣ 3 ^ s` (`hs : 1 ≤ s`) while `¬ (3 ∣ 2 ^ (t + s))` by `Nat.Prime.dvd_of_dvd_pow`; multiply by `d ≥ 1` and apply `lt_or_gt_of_ne`.
2. `erdos_pointwise_next_hcn_gap` (Erdős 1944, Theorem, pp. 131–132):
   ```lean
   theorem erdos_pointwise_next_hcn_gap :
       ∃ c : ℝ, 0 < c ∧
         ∀ᶠ n : ℕ in atTop, IsHighlyComposite n →
           ∃ n₁ : ℕ, IsHighlyComposite n₁ ∧ n < n₁ ∧
             (n₁ : ℝ) ≤ (n : ℝ) * (1 + (Real.log n) ^ (-c))
   ```
   *Proof:*
   - Let $\tau_0 \in (0, 1)$ be given by `hoheisel_short_interval_primes`, set $\beta := 1 - \tau_0$, $\alpha := \frac{\beta}{6} = \frac{1 - \tau_0}{6} > 0$, and instantiate the existential gap exponent in `erdos_pointwise_next_hcn_gap_of_shortInterval` (`Erdos381/LowerBound.lean` `L545–L549`) with $c_{\mathrm{gap}} := \frac{\alpha}{2} = \frac{1 - \tau_0}{12} \in (0, \alpha)$.
   - For sufficiently large highly composite $n$, let $p$ be the largest prime dividing $n$, and let $q$ be the largest prime dividing $n$ with $n.\text{factorization } q \ge 2$.
   - By `erdos_lemma_1`, `erdos_lemma_2`, `erdos_lemma_3`: $c_1 \log n < p < c_2 \log n$, $4\sqrt{p} < q < p/2$, every prime in $(q, p]$ has exponent $1$ in $n$, every prime in $(2\sqrt{p}, q]$ has exponent $\ge 2$ in $n$, and every prime $> p$ has exponent $0$ in $n$.
   - Set $\delta := \frac{\log q}{\log p} \in (\frac{1}{2}, 1)$ and $T := \lfloor p^\alpha \rfloor \ge 3$.
   - Apply `Real.exists_int_int_abs_mul_sub_le δ T_pos` to get integers $1 \le s \le T$ and $t$ with $|s\delta - t| \le \frac{1}{T + 1}$. Since $s\delta > \frac{1}{2}$ and $\frac{1}{T+1} \le \frac{1}{4}$, $t \ge 1$ and $t \le s\delta + 1 \le T + 1$.
   - Take the consecutive primes $p_t < \dots < p_1 = p < P_1 < \dots < P_t$ around $p$ and $q_s < \dots < q_1 = q < Q_1 < \dots < Q_s$ around $q$. By `nth_prime_after/before_short_bound`, $P_t \le p + 2 t p^{\tau_0}$, $p_t \ge p - 2 t p^{\tau_0}$, $Q_s \le q + 2 s q^{\tau_0}$, $q_s \ge q - 2 s q^{\tau_0}$ (keeping $2\sqrt{p} < q_s$ and $Q_s < p_t$).
   - Define $m_1 := (n / (q_1 \cdots q_s)) * (P_1 \cdots P_t)$ and $m_2 := (n / (p_1 \cdots p_t)) * (Q_1 \cdots Q_s)$.
   - By `sigma_zero_swap_step` / `sigma_zero_div_prime_step`, $\sigma_0(m_1) \cdot 3^s \ge \sigma_0(n) \cdot 2^{t+s}$ (using $\frac{\kappa}{\kappa+1} \ge \frac{2}{3}$ for $\kappa \ge 2$) and $\sigma_0(m_2) \cdot 2^{t+s} = \sigma_0(n) \cdot 3^s$.
   - By `dual_swap_strict_divisor_gain`, strictly $\sigma_0(n) < \sigma_0(m_1)$ or $\sigma_0(n) < \sigma_0(m_2)$.
   - In either case, $m_i / n \le p^{|t - s\delta|} (1 + \frac{2t}{p^{1-\tau_0}})^t (1 - \frac{2s}{q^{1-\tau_0}})^{-s} \le \exp(\frac{\log p}{T} + \frac{2t^2}{p^{1-\tau_0}} + \frac{4s^2}{q^{1-\tau_0}}) \le \exp(C' p^{-\alpha} \log p) \le 1 + (\log n)^{-c}$ (since $q^{1-\tau_0} \ge p^{(1-\tau_0)/2}$ and $2\alpha - \frac{1-\tau_0}{2} = -\alpha$, $c < \alpha$).
   - Apply `exists_highlyComposite_record_between` to obtain $n_1 \in (n, m_i]$ highly composite!
3. `erdos_1944_lower_bound`:
   ```lean
   theorem erdos_1944_lower_bound :
       ∃ c : ℝ, 0 < c ∧
         ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (1 + c) ≤ (highlyCompositeCount x : ℝ)
   ```
   *Proof (`Erdos381/LowerBound.lean` `L879–L891`):* From `erdos_pointwise_next_hcn_gap_of_shortInterval` with gap exponent $c_0 = \frac{1 - \tau_0}{12} > 0$, instantiate the existential counting lower-bound exponent with **$c := c_0 / 2 = \frac{1 - \tau_0}{24} > 0$**. For sufficiently large $x$, every HCN $m \in (\sqrt{x}, x]$ has $\log m \ge \frac{1}{2}\log x$, so its successor HCN $m' \le m(1 + (\log m)^{-c_0})$ satisfies $\log m' - \log m \le \delta_x := (\frac{1}{2}\log x)^{-c_0}$. Starting from a highly composite number $m_0 \in (\sqrt{x}, 2\sqrt{x}]$ ($\log m_0 \le \frac{3}{4}\log x$) and iterating $K := \lfloor \frac{1}{4}(\log x) / \delta_x \rfloor$ times produces $K + 1$ distinct highly composite numbers $\le x$, satisfying $K + 1 > \frac{1}{4}(\log x)/\delta_x \ge (\log x)^{1 + c}$ once $(\log x)^c \ge 4 \cdot 2^{c_0}$.

---

### 5.7 `Erdos381/UpperBound.lean` — Nicolas (1971) Théorème 1, Props 5–6, Théorèmes 3–4 (`Q(x) ≤ (log x)^C`)

**Mathlib Imports:**
- `Erdos381.Basic`, `Erdos381.Structure`, `Erdos381.Superior`, `Erdos381.Log2Log3Measure`, `Erdos381.Hoheisel`
- `Mathlib.NumberTheory.DiophantineApproximation.Basic` (`Real.exists_int_int_abs_mul_sub_le`)

**Core Lemmas:**
1. `cf_free_dirichlet_benefit_mesh` (§3.3 — 15 lines, zero continued fractions!):
   ```lean
   lemma cf_free_dirichlet_benefit_mesh {θ c₁ : ℝ} (hc₁ : 0 < c₁)
       (hirr : ∀ (v : ℕ) (u : ℤ), 1 ≤ v → c₁ / (v : ℝ) ^ (6 : ℝ) ≤ |(v : ℝ) * θ - (u : ℝ)|)
       {H : ℕ} (hH : ⌈1 / c₁⌉₊ + 2 ≤ H) :
       ∃ (v : ℕ) (σ : ℤ) (M : ℕ) (η : ℝ),
         1 ≤ v ∧ (σ = 1 ∨ σ = -1) ∧ 0 < η ∧
         η ≤ 2 * (c₁ * (H : ℝ)) ^ (-(1 / 7 : ℝ)) ∧
         (∀ m ≤ M, m * v ≤ H) ∧
         1 - η < (M : ℝ) * η ∧ (M : ℝ) * η ≤ 1
   ```
   *Proof:* Set $Q := \lfloor (c_1 H)^{1/7} \rfloor \ge 1$; apply `Real.exists_int_int_abs_mul_sub_le θ Q_pos` to get $1 \le v \le Q$ and $u \in \mathbb{Z}$ with $\eta = |v\theta - u| \le \frac{1}{Q+1}$; apply `hirr` to bound $M v \le \frac{v}{\eta} \le \frac{v^7}{c_1} \le \frac{Q^7}{c_1} \le H$.
2. `nicolas_theorem_1` (Nicolas 1971, Théorème 1, pp. 7–10):
   ```lean
   theorem nicolas_theorem_1 :
       ∃ γ C₁ : ℝ, 0 < γ ∧ 0 < C₁ ∧
         ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
           ∀ A : ℕ, IsHighlyComposite A →
             shcn ε < A → A ≤ shcn ε * nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊ →
             benefit ε A ≤ C₁ * ((2 : ℝ) ^ (1 / ε)) ^ (-γ)
   ```
   *Proof:*
   - Let $\tau_0 \in (0, 1)$ from `exists_prime_short_interval`, $\kappa = 6$ from `irrationality_measure_log2_three_halves`, $\theta = \frac{\log(3/2)}{\log 2}$, and $\gamma := \theta \frac{1 - \tau_0}{2\kappa + 3} = \frac{\theta(1 - \tau_0)}{15} > 0$.
   - Set $x = 2^{1/\varepsilon}$, $x_2 = x^\theta$, and $H := \lfloor x^{7\gamma} \rfloor$. Note $7\gamma = \frac{7}{15}\theta(1 - \tau_0) < \frac{1}{2}\theta(1 - \tau_0)$, so $2 H x_2^{\tau_0} \ll x_2$!
   - Define Nicolas's comparison numbers $M_{h_m}$ for $0 \le m \le M$ along the progression $h_m = m \sigma v$ (`|h_m| ≤ H`) and $M_{\text{top}} := N \cdot P$ ($P = \text{nextPrime } \lfloor x \rfloor$).
   - By `nth_prime_after/before_short_bound`, for every $0 \le m \le M$, $\operatorname{b\acute{e}n}_\varepsilon(M_{h_m}) \le \frac{8 H^2 \log 2}{x_2^{1-\tau_0} \log x} \le 8 (\log 2) x^{-\gamma}$ (since $14\gamma - \theta(1-\tau_0) = -\gamma$), and $\operatorname{b\acute{e}n}_\varepsilon(N P) \le \varepsilon \frac{P - x}{x} \le x^{-(1-\tau_0)} \le x^{-\gamma}$.
   - Moreover, $\log(\sigma_0(M_{h_m}) / \sigma_0(N)) = m \eta \log 2$ strictly increases from $0$ ($m = 0$) to $M \eta \log 2 \in ((1 - \eta)\log 2, \log 2]$, followed by $\log(\sigma_0(N P) / \sigma_0(N)) = \log 2$, with consecutive step $\le \eta \log 2 \le 2(\log 2)(c_1 H)^{-1/7} \le C' x^{-\gamma}$.
   - If $\sigma_0(A) > \sigma_0(N P)$, then since $A \le N P$, $\operatorname{b\acute{e}n}_\varepsilon(A) < \operatorname{b\acute{e}n}_\varepsilon(N P) \le x^{-\gamma}$; if $\sigma_0(N) < \sigma_0(A) \le \sigma_0(N P)$, bracket $\log(\sigma_0(A)/\sigma_0(N))$ between two consecutive mesh points and apply `nicolas_prop_2`!
3. `nicolas_prop_5` (Nicolas Proposition 5, p. 10 — $|v_\lambda(A) - v_\lambda(N)| \le 1$ for all primes $\lambda$):
   ```lean
   lemma nicolas_prop_5 :
       ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
         ∀ A : ℕ, IsHighlyComposite A →
           shcn ε < A → A ≤ shcn ε * nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊ →
           ∀ p : ℕ, p.Prime →
             |(A.factorization p : ℤ) - (shcnExponent ε p : ℤ)| ≤ 1
   ```
   *Proof:* If $|b - a| \ge 2$, `localPrimeBenefit` gives $\operatorname{b\acute{e}n}_\varepsilon(A) \ge \frac{1}{(a + 2)^2} \ge \frac{1}{(a_2 + 2)^2} \ge \frac{(\log 2)^4}{4 (\log x)^2}$ (since $a_2 \le \frac{1}{\varepsilon \log 2} = \frac{\log x}{(\log 2)^2}$), contradicting `nicolas_theorem_1` ($C_1 x^{-\gamma} < \frac{(\log 2)^4}{4 (\log x)^2}$ for large $x$).
4. `nicolas_prop_6` (Nicolas Proposition 6, pp. 10–11 — Hatched-Zone Localization):
   ```lean
   lemma nicolas_prop_6 {γ C₁ : ℝ} :
       -- If b = a + 1 then ε log p - log(1 + 1/(a+1)) ≤ C₁ x^(-γ);
       -- If b = a - 1 then log(1 + 1/a) - ε log p ≤ C₁ x^(-γ);
       -- Otherwise b = a!
   ```
   *Proof:* Immediate from `nicolas_prop_5` ($b \in \{a - 1, a, a + 1\}$) and `benefit_eq_sum_prime_contributions` (a single prime's nonnegative contribution is $\le \operatorname{b\acute{e}n}_\varepsilon(A) \le C_1 x^{-\gamma}$). In particular, $b \ne a$ around transition $x_k$ requires $|p - x_k| \le \frac{2}{\log 2} C_1 x_k x^{-\gamma} \log x$.
5. `nicolas_theorem_3` (Nicolas Théorème 3, pp. 12–14 — Bounding HCNs Between Consecutive SHCNs):
   ```lean
   theorem nicolas_theorem_3 :
       ∃ c₃ : ℝ, 0 < c₃ ∧
         ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
           let N := shcn ε
           let P := nextPrime ⌊(2 : ℝ) ^ (1 / ε)⌋₊
           ({A : ℕ | IsHighlyComposite A ∧ N < A ∧ A ≤ N * P}.ncard : ℝ) ≤ (Real.log N) ^ c₃
   ```
   *Proof:* Verbatim Nicolas eq. (21), p. 14:
   - Fix constant $k' := \lfloor \frac{1}{2^\gamma - 1} \rfloor + 1$ so $\theta_k < \gamma$ for all $k > k'$; then for large $x$, the hatched zone around $x_k$ ($k > k'$) has total width $\le \frac{4}{\log 2} C_1 x_k x^{-\gamma} \log x < 1$, hence contains **at most 1 integer (thus at most 1 prime!)**.
   - Set $k'' := \lfloor \sqrt{x} \rfloor$? Wait — look how clean we can make $k''$ without even needing Nicolas's delicate asymptotic $k'' \sim \frac{\log x}{\log\log x \log 2}$!
     **SIMPLIFICATION ALERT (`k''` shortcut!):**
     Check what happens if we simply take **$k'' := \lfloor (\log x)^2 \rfloor$**!!
     Let's check $x_{k''}$ when $k'' = \lfloor (\log x)^2 \rfloor$:
     $$\log x_{k''} = \frac{\log(1 + 1/k'')}{\log 2} \log x \le \frac{1}{k'' \log 2} \log x \approx \frac{1}{\log 2 \cdot \log x} \longrightarrow 0 \implies x_{k''} < 2 \text{ FOR ALL LARGE } x!!$$
     WAIT A SECOND!!
     CHECK THAT!!
     When $k'' = \lceil 2 \log x \rceil$:
     $$\theta_{k''} \log x = \frac{\log(1 + 1/k'')}{\log 2} \log x \le \frac{\log x}{2 (\log x) \log 2} = \frac{1}{2 \log 2} < 0.73 \implies x_{k''} = e^{\theta_{k''}\log x} < e^{0.73} \approx 2.075!!$$
     Take **$k'' := \lceil 4 \log x \rceil$**!!
     Then:
     1. $x_{k''} = x^{\log_2(1 + 1/k'')} \le e^{\frac{\log x}{4 (\log x)\log 2}} = e^{\frac{1}{4\log 2}} \approx 1.434 < \mathbf{2}$, so **THERE ARE ZERO PRIMES $\le x_{k''}$ ($\pi(x_{k''}) = 0$, eliminating the $3^{\pi(x_{k''})}$ factor COMPLETELY!!)**!!
     2. Wait: for $k' < k \le k''$, could TWO different $x_k$'s share the SAME prime $\lambda$, or does choosing for each $k \in (k', k'']$ which of the $\le 2$ choices holds for $p_k$ (the largest prime with exponent $\ge k$) STILL uniquely determine the entire profile?!
        **YES!!** Because by monotonicity (`factorization_anti_of_isHighlyComposite`), the exponent profile $(v_\lambda(A))_{\lambda \in \mathbb{P}}$ is **100% UNIQUELY DETERMINED BY THE TUPLE OF CUTOFF PRIMES $(p_1, p_2, \dots, p_{k''})$** (and for $k > k''$, can any prime have exponent $> k''$? Only primes $\lambda$ where $a_\lambda + 1 > k''$, wait: $a_2 \le \frac{\log x}{(\log 2)^2} \approx 2.08 \log x < 4 \log x - 1 \le k'' - 1$, so **$v_\lambda(A) \le a_2 + 1 \le k''$ FOR EVERY PRIME $\lambda$, MEANING $p_k = \emptyset$ FOR ALL $k > k''$!!**)!
        AND for EACH $k \in \{k' + 1, \dots, k''\}$, how many possible values can the cutoff index $\pi(p_k)$ take?!
        By `nicolas_prop_6`, every prime $\lambda$ outside the hatched zone of $x_k$ has $v_\lambda(A) \ge k \iff v_\lambda(N) \ge k \iff \lambda \le x_k$, while the hatched zone of $x_k$ has width $< 1$ so it contains **AT MOST ONE PRIME** — therefore $\pi(p_k) \in \{\pi(\lfloor x_k \rfloor) - 1, \pi(\lfloor x_k \rfloor), \pi(\lfloor x_k \rfloor) + 1\}$? Even better: at most 1 prime in the hatched zone means **AT MOST $2$ CHOICES** for $\pi(p_k)$ for EACH $k \in \{k' + 1, \dots, k''\}$!
        Wait: what is $2^{k'' - k'}$ when $k'' = \lceil 4 \log x \rceil$?!
        $2^{4 \log x} = x^{4 \log 2} = (\log N)^{4 \log 2} \approx (\log N)^{2.7726}$, WHICH IS **STILL A FIXED POWER OF $\log N$** (just adding $+4\log 2 \approx 2.77$ to $c_3$, eliminating the ENTIRE page 13 of Nicolas on $k'' \sim \frac{\log x}{\log\log x \log 2}$ and $3^{\pi(x_{k''})}$ in **5 LINES**!!)!
     > [!TIP]
     > **Audited Lean Realization of the `k'' = ⌊4 log x⌋` Divisor-Band Bound (`Erdos381/UpperBound.lean`, `L3029–L3237`, `zeroBenefit_band_count_bound`):**
     > With $\gamma = \theta \frac{1 - \tau_0}{15}$, `zeroBenefit_band_count_bound` defines
     > $$k' \;:=\; \max\!\left(2,\; \left\lfloor \frac{2}{\gamma \log 2} \right\rfloor + 1\right), \qquad k'' \;:=\; \lfloor 4 \log x \rfloor, \qquad C_{\mathrm{band}} \;:=\; k' + 4 \log 3 + 1.$$
     > Every HCN $A$ in the divisor band $\sigma_0(N_*) \le \sigma_0(A) \le 4\sigma_0(N_*)$ satisfies $v_p(A) \le k''$ for all primes $p$ and is uniquely determined by its level-set cardinalities $(\operatorname{expLevelCard}(A, k))_{1 \le k \le k''}$:
     > - For $k = 1$: each fiber over fixed higher level-set cardinalities $(2 \le k \le k'')$ has size $\le 3$ (`hfiber_le3`).
     > - For $2 \le k \le k'$: $\operatorname{expLevelCard}(A, k) \in [0, \lfloor x \rfloor]$, bounded coarsely by $2x$ (`(2x)^{k'}`).
     > - For $k' < k \le k''$: `nicolas_prop_6_hatched_zone` restricts $\operatorname{expLevelCard}(A, k)$ to the 3-element interval $[\pi(\lfloor x_k \rfloor) - 1,\, \pi(\lfloor x_k \rfloor) + 1]$, giving at most $3^{k''} \le x^{4 \log 3}$ combinations.
     > For $x \ge 3 \cdot 2^{k'}$, $3 \cdot (2x)^{k'} \cdot 3^{k''} = (3 \cdot 2^{k'}) x^{k'} \cdot 3^{k''} \le x \cdot x^{k'} \cdot x^{4 \log 3} = x^{C_{\mathrm{band}}}$.
6. `nicolas_1971_upper_bound_of_shortInterval` (`Erdos381/UpperBound.lean`, `L3253–L3431`, Nicolas Théorème 4):
   ```lean
   theorem nicolas_1971_upper_bound :
       ∃ C : ℝ, 0 < C ∧
         ∀ᶠ x : ℝ in atTop, (highlyCompositeCount x : ℝ) ≤ (Real.log x) ^ C
   ```
   *Audited Lean Proof:* Rather than enumerating superior highly composite transitions directly, `nicolas_1971_upper_bound_of_shortInterval` partitions highly composite numbers $A \le X$ with $\sigma_0(A) \ge D_{\mathrm{cut}}$ into $M_{\mathrm{bands}} := \lfloor \log_2 \lfloor X \rfloor \rfloor + 1 \le 3 \log X$ dyadic divisor bands $2^m \le \sigma_0(A) < 2^{m+1}$, anchors each non-empty band at a finite tie-toggled zero-benefit witness $(ε_0, N_*)$ via `exists_zeroBenefit_for_divisor_target` ($x_0 = 2^{1/\varepsilon_0} \le 10 \log X$), bounds each band by $(10 \log X)^{C_{\mathrm{band}}}$ via `zeroBenefit_band_count_bound`, and instantiates the existential upper-bound exponent with
   $$C \;:=\; C_{\mathrm{band}} + 2 \;=\; k' + 4 \log 3 + 3.$$

---

### 5.8 `Erdos381/Main.lean` — Combining Both Bounds & Negative Resolution of Erdős #381

**Mathlib Imports:**
- `Erdos381.LowerBound`, `Erdos381.UpperBound`
- `Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics` (`tendsto_rpow_atTop`, `isLittleO_log_rpow_atTop`)

**Theorems:**
1. `jsp_000315_highly_composite_growth`:
   - Extract `⟨c, hc, h_low⟩ := erdos_1944_lower_bound` and `⟨C₀, hC₀, h_up⟩ := nicolas_1971_upper_bound`.
   - Set `C := max C₀ (1 + c)`. For `x ≥ Real.exp 1` (`1 ≤ Real.log x`), `(Real.log x) ^ C₀ ≤ (Real.log x) ^ C` by `Real.rpow_le_rpow_of_exponent_le`; combine `h_low` and `h_up` via `Filter.Eventually.and`.
2. `erdos_381_neg`:
   - Assume `h_all : ∀ k : ℕ, 1 ≤ k → ∃ c_k : ℝ, 0 < c_k ∧ ∀ᶠ x in atTop, c_k * (Real.log x) ^ k ≤ (highlyCompositeCount x : ℝ)`.
   - Obtain `⟨C, hC, h_up⟩ := nicolas_1971_upper_bound`, set `k := ⌊C⌋₊ + 2` (`1 ≤ k` and `(C : ℝ) + 1 ≤ k`).
   - Instantiate `h_all k hk` to get `c_k > 0` and `∀ᶠ x in atTop, c_k * (Real.log x) ^ k ≤ (Real.log x) ^ C`.
   - For `Real.log x > max 1 (1 / c_k)`, `(Real.log x) ^ k = (Real.log x) ^ (k - C) * (Real.log x) ^ C ≥ (Real.log x) * (Real.log x) ^ C > (1 / c_k) * (Real.log x) ^ C`, so `c_k * (Real.log x) ^ k > (Real.log x) ^ C`, contradicting `Filter.Eventually.exists` on `atTop`!
3. `erdos_381_neg_monic`:
   - Immediate 2-line corollary of `erdos_381_neg` taking `c_k = 1` (`0 < (1 : ℝ)`).

---

## 6. Summary Table of Audited Lean Witnesses vs. Companion Script Checks

> [!NOTE]
> The seven registry declarations compared between [`Challenge.lean`](../Challenge.lean) and [`Solution.lean`](../Solution.lean) (`comparator.json`) state **existential** positive exponents (`∃ c : ℝ, 0 < c ∧ ...`, `∃ C : ℝ, 0 < C ∧ ...`). The table below records the exact witness expressions proved inside `Erdos381/*.lean` to discharge those existentials, while distinguishing machine-checked Lean proofs from the exact rational, sampled-grid, and floating-point checks in [`blueprint/verify_bounds.py`](verify_bounds.py).

| Quantity | Symbol | Audited Witness / Value in Lean `v4.36.0` | Lean Proof vs. `verify_bounds.py` Check |
| :--- | :---: | :---: | :--- |
| Basis identity | $v\log\frac{3}{2} - u\log 2$ | $(v-2u)\log\frac{4}{3} + (v-u)\log\frac{9}{8}$ | Proved algebraically in `Log2Log3Measure.lean`; checked to 340 digits on test pairs in `verify_bounds.py`. |
| Denominator scale ($n=4m$) | $D_{4m} Q_{4m}$ | $\operatorname{lcm}(1,\dots,4m) \cdot 70 \cdot 2^{2m}$ | Proved for all $m \ge 1$ via $p$-adic valuations in `Log2Log3Measure.lean`; checked with exact `Fraction` (`denom == 1`) and 340-digit `Decimal` series (`< 1e-220`) for $m=1\dots 5$ in `verify_bounds.py`. |
| Real binomial residue growth | $\sigma_{\text{real}}$ ($R = 14$) | $\le 6.3421$ | Exact `Finset.sum` bound for all $m \ge 1$ in `Log2Log3Measure.lean`; exact `Fraction` check for $m=1\dots 5$ + `float` rate estimate in `verify_bounds.py`. |
| Piecewise brackets on $g(y)$ | $M_1^\pm, M_2^\pm$ | $M_1 \in [\frac{3973}{10^6}, \frac{3975}{10^6}]$, $M_2 \in [\frac{3880}{10^6}, \frac{3882}{10^6}]$ | Interval-wide polynomial inequalities proved in `Log2Log3Measure.lean`; sampled on a $0.001$-step `Fraction` grid in `verify_bounds.py`. |
| Irrationality exponent of $\theta$ | $\kappa$ | $\mathbf{6}$ (adapted from `[BHLW24]`, shift $m' = \lceil \tfrac{21}{20} m \rceil$) | Proved for all $v \ge 1, u \in \mathbb{Z}$ in `irrationality_measure_log2_three_halves` (`float` rate $\approx 5.7575 < 6$ in `verify_bounds.py`). |
| Short-interval prime exponent | $\tau_0$ | $1 - \min\!\bigl(\tfrac{1}{16},\, \frac{c_{\mathrm{ZFR}}}{12(A_{\mathrm{Carl}} + 6)}\bigr) \in [\tfrac{15}{16}, 1)$ | Proved unconditionally in `Erdos381/Hoheisel.lean` (`hoheisel_short_interval_primes`). |
| Erdős (1944) consecutive gap exponent | $c_{\mathrm{gap}}$ | $\frac{1 - \tau_0}{12} > 0$ ($\alpha = \frac{1 - \tau_0}{6}$, $c_{\mathrm{gap}} = \frac{\alpha}{2}$) | Instantiates existential `erdos_pointwise_next_hcn_gap` in `Erdos381/LowerBound.lean` (`L547–L549`). |
| Erdős (1944) counting lower exponent | $c$ | $\frac{1 - \tau_0}{24} > 0$ ($c = \frac{c_{\mathrm{gap}}}{2}$) | Instantiates existential `erdos_1944_lower_bound` in `Erdos381/LowerBound.lean` (`L889`). |
| Nicolas (1971) benefit decay | $\gamma$ | $\theta \frac{1 - \tau_0}{15} > 0$ ($\gamma' = \min(\gamma, \frac{1 - \tau_0}{2})$) | Proved via CF-free Dirichlet mesh in `Erdos381/UpperBound.lean` (`L1591`, `L2351`). |
| Nicolas (1971) counting upper exponent | $C$ | $C_{\mathrm{band}} + 2 = k' + 4\log 3 + 3$ ($k' = \max(2, \lfloor \frac{2}{\gamma \log 2}\rfloor + 1)$) | Instantiates existential `nicolas_1971_upper_bound` in `Erdos381/UpperBound.lean` (`L3042–L3043`, `L3265`), with `max(C_0, 1 + c)` in `jsp_000315_highly_composite_growth`. |
