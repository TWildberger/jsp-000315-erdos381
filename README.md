# Erdős Problem #381 (`JSP-000315`) — Two-Sided Growth of Ramanujan's Highly Composite Numbers

**Authors:** Tyler Wildberger ([ORCID: `0009-0004-8896-0539`](https://orcid.org/0009-0004-8896-0539)) and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*, [ORCID: `0009-0007-0497-5998`](https://orcid.org/0009-0007-0497-5998))¹

> ¹ *This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).*

Clean-room, `0`-`sorry`, `0`-custom-axiom, `0`-`native_decide` **Lean 4.36.0** formalization of **Erdős Problem #381** (`JSP-000315`), establishing the existential two-sided power-of-logarithm growth of the counting function $Q(x)$ of Ramanujan's highly composite numbers (OEIS [A002182](https://oeis.org/A002182)):

$$\exists c, C \in \mathbb{R},\quad 0 < c \;\land\; 1 + c \le C \;\land\; \forall^\infty x,\quad (\log x)^{1 + c} \;\le\; Q(x) \;\le\; (\log x)^C.$$

This repository formalizes both classical primary bounds and their analytic/Diophantine prerequisites from first principles on stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):
1. **P. Erdős (1944)**, *On highly composite numbers*, *J. London Math. Soc.* **19**, 130–133 (`[Er44]`): consecutive ratio bound $n_{i+1} \le n_i (1 + (\log n_i)^{-c})$ and counting lower bound $Q(x) \ge (\log x)^{1 + c}$ for some $c > 0$.
2. **J.-L. Nicolas (1971)**, *Répartition des nombres hautement composés de Ramanujan*, *Canad. J. Math.* **23**, 116–130 (`[Ni71]`): superior highly composite benefit bounds and counting upper bound $Q(x) \le (\log x)^C$ for some $C > 0$, resolving Erdős's 1944 question negatively under both equivalent universal formulations (`erdos_381_neg`: $\neg \forall k \ge 1,\ \exists c_k > 0,\ \forall^\infty x,\ c_k(\log x)^k \le Q(x)$, and `erdos_381_neg_monic`: $\neg \forall k \ge 1,\ \forall^\infty x,\ (\log x)^k \le Q(x)$).
3. **A. Bouchelaghem, Y. He, Y. Li, and Q. Wu (2024)**, *On the linear independence measures of logarithms of rational numbers. II*, *J. Korean Math. Soc.* **61** (2), 293–307 (`[BHLW24]`): explicit real Padé integral construction ($a = 3, m = 1$ on $[35, 40]$ and $[40, 42]$), adapted in `Erdos381/Log2Log3Measure.lean` via even half-degrees $n = 4m$, an elementary real-variable binomial residue bound at $R = 14$, and a two-index piecewise rational shift $m' = \lceil \tfrac{21}{20} m \rceil$ to prove $|v \log_2(3/2) - u| \ge c_1 v^{-6}$ without Baker theory, complex contours, or Hata determinants.
4. **G. Hoheisel (1930)**, *Primzahlprobleme in der Analysis*, *Sitzungsber. Preuss. Akad. Wiss., Phys.-Math. Kl.* (1930), 580–588 ([zbMATH / JFM `56.0172.02`](https://zbmath.org/56.0172.02)): unconditional existence of primes in short intervals $(y, y + y^{\tau_0}]$ for a fixed $\tau_0 \in (0, 1)$, proved from scratch via Littlewood's zero-free region and Carlson's $L^2$ zero-density theorem for $\zeta(s)$.

## Module Layout & Verification Status (`24,046` Lines, `0` `sorry`s, `0` `native_decide`)

| Module | Lines | Status | Mathematical Content |
| :--- | :---: | :---: | :--- |
| `Challenge.lean` | `129` | **Challenge spec** | Stock-Mathlib existential challenge statements (`Erdos381Challenge.erdos_pointwise_next_hcn_gap`, `erdos_1944_lower_bound`, `nicolas_1971_upper_bound`, `jsp_000315_highly_composite_growth`, `jsp_000315_highly_composite_growth_nat`, `erdos_381_neg`, `erdos_381_neg_monic`). |
| `Solution.lean` | `146` | **`0` `sorry`s** | Palomar solution module discharging all seven `Challenge.lean` statements unconditionally (`comparator.json`). |
| `Erdos381/Basic.lean` | `1,556` | **`0` `sorry`s** | Core definitions (`IsHighlyComposite`, `highlyCompositeCount`, `Nat.divisors.card` & `Finset.Icc` equivalences), divisor-record projection, prime-swap divisor identities, exponent monotonicity, primorial divisibility, and Erdős (1944) Lemmas 1–3. |
| `Erdos381/AnalyticTools.lean` | `1,186` | **`0` `sorry`s** | Dirichlet Diophantine approximation, Chebyshev dyadic prime bounds, and Ramanujan–Nicolas superior highly composite envelope (`superiorHCN`, `optExp`, `localGain`, `benefit`). |
| `Erdos381/Log2Log3Measure.lean` | `2,371` | **`0` `sorry`s** | Adapted Bouchelaghem–He–Li–Wu (2024) real-variable Padé proof of polynomial irrationality measure for $\log_2(3/2)$ (`irrationality_measure_log2_three_halves`, exponent $6$). |
| `Erdos381/LowerBound.lean` | `1,018` | **`0` `sorry`s** | Erdős (1944) dual prime-swap divisor gain (`3^s ≠ 2^(t+s)`), disjoint-block short-interval prime clusters, pointwise successor gap $n_{i+1} \le n_i(1 + (\log n_i)^{-c})$ ($c = (1 - \tau_0)/12$), and counting lower bound $Q(x) \ge (\log x)^{1+c}$ ($c = (1 - \tau_0)/24$). |
| `Erdos381/UpperBound.lean` | `3,505` | **`0` `sorry`s** | Nicolas (1971) Propositions 2–6, finite tie-toggling zero-benefit anchor `exists_zeroBenefit_for_divisor_target` (bypassing Six Exponentials), continued-fraction-free Dirichlet benefit mesh, and Theorems 1, 3, and 4 ($Q(x) \le (\log x)^C$ with $C = C_{\mathrm{band}} + 2$, $C_{\mathrm{band}} = k' + 4 \log 3 + 1$). |
| `Erdos381/HoheiselZFR.lean` | `5,249` | **`0` `sorry`s** | Kusmin–Landau + $k$-fold Weyl–van der Corput exponential sum bounds, Landau–Blaschke–`BorelCaratheodory` logarithmic-derivative decomposition, and Littlewood's zero-free region (`littlewood_zero_free_region`). |
| `Erdos381/HoheiselZeroDensity.lean` | `4,858` | **`0` `sorry`s** | 4th-order Euler–Maclaurin continuation on $\operatorname{Re}(s) > -3$, zero-avoiding horizontal/vertical cuts, Möbius-mollified $L^2$ rectangle Cauchy estimates, and Carlson's zero-density theorem (`carlson_zero_density`). |
| `Erdos381/Hoheisel.lean` | `3,891` | **`0` `sorry`s** | Entire cubic B-spline Mellin smoothing kernel, `dslope` rectangle residue extraction, unconditional proof of `hoheisel_short_interval_primes` ($\tau_0 = 1 - \min(1/16, c_{\mathrm{ZFR}} / (12(A_{\mathrm{Carl}} + 6)))$), and unconditional top-level Erdős (1944) + Nicolas (1971) theorems. |
| `Audit.lean` | `112` | **`0` `sorry`s** | Compile-time `collectAxioms` check enforcing `[propext, Classical.choice, Quot.sound]` across all 37 core and challenge theorems (`0` `sorryAx`, `0` custom axioms, `0` `Lean.ofReduceBool`). |

## Building & Multi-Kernel Verification

- **Metadata, source hygiene, build, and standalone C++ kernel replay (Linux or macOS):**
  ```bash
  ruby scripts/validate-formalization.rb formalization.yaml
  python3 scripts/check-lean-sources.py
  lake exe cache get
  LEAN_NUM_THREADS=2 lake build
  lake env leanchecker --fresh Solution
  ```
- **Palomar-equivalent 3-kernel `lake comparator` check (Linux with `bubblewrap` `bwrap` installed):**
  ```bash
  LEAN_NUM_THREADS=2 ./scripts/verify-comparator.sh
  ```
  `./scripts/verify-comparator.sh` verifies `bwrap` availability, injects the `leanprover/lean4:v4.36.0` toolchain's bundled `nanoda_bin` and `con-ron` binaries into a temporary Comparator config, and runs `lake comparator --config "$config"` (which sandboxes verification under `bwrap` and checks **3 distinct kernel implementations**: Lean's C++ kernel, `con-ron`, and `nanoda_bin`, matching Palomar's mechanical verification pipeline).
- **Separate author-run external checkers (Ubuntu 24.04, `leanprover/lean4:v4.36.0`, `bubblewrap 0.9.0`):**
  In addition to `./scripts/verify-comparator.sh` and Lean's two standalone C++ `.olean` replay modes (`lake env leanchecker --fresh Solution` and `leanchecker-paranoid`), the authors exported the `Solution` declaration cone via `leanexport` (`lean4export 3.1.0` NDJSON) and verified it independently with `con-leche --verified --jobs=4` and `lean4lean --import` — covering **five distinct kernel implementations** (`Lean`'s C++ kernel, `con-ron`, `nanoda_bin`, `con-leche`, and `lean4lean`).

See [`PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md`](./PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md) and [`blueprint/FULL_PROOF_BLUEPRINT.md`](./blueprint/FULL_PROOF_BLUEPRINT.md) for the mathematical exposition and audited Lean witnesses. The companion script [`blueprint/verify_bounds.py`](./blueprint/verify_bounds.py) provides auxiliary sanity checks (exact `Fraction` denominator-clearing checks for $m = 1, \dots, 5$ and exact integer DP enumeration of highly composite numbers $\le 10^{13}$, together with 340-digit `Decimal` series tolerance checks, $0.001$-step rational-grid sampling of $g(y)$, and floating-point exponent estimates); all interval-wide inequalities and asymptotic bounds are certified by the Lean proofs themselves.
