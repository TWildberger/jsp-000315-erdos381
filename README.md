# Erdős Problem #381 (`JSP-000315`) — Two-Sided Growth of Ramanujan's Highly Composite Numbers

**Authors:** Tyler Wildberger ([ORCID: `0009-0004-8896-0539`](https://orcid.org/0009-0004-8896-0539)) and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*, [ORCID: `0009-0007-0497-5998`](https://orcid.org/0009-0007-0497-5998))¹

> ¹ *This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).*

Clean-room **Lean 4.36.0** formalization of **Erdős Problem #381** (`JSP-000315`) with **`0` `sorry`s in `Solution.lean` and all proof modules** (`Challenge.lean` contains only the `7` intentional Palomar `lake comparator` challenge target `sorry` placeholders and `0` `sorry`s in definitions), `0` custom axioms, and `0` `native_decide`, establishing the existential two-sided power-of-logarithm growth of the counting function $Q(x)$ of Ramanujan's highly composite numbers (OEIS [A002182](https://oeis.org/A002182)):

$$\exists c, C \in \mathbb{R},\quad 0 < c \;\land\; 1 + c \le C \;\land\; \forall^\infty x,\quad (\log x)^{1 + c} \;\le\; Q(x) \;\le\; (\log x)^C.$$

This repository formalizes both classical primary bounds and their analytic/Diophantine prerequisites from first principles on stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):
1. **P. Erdős (1944)**, *On highly composite numbers*, *J. London Math. Soc.* **19**, 130–133 (`[Er44]`): consecutive ratio bound $n_{i+1} \le n_i (1 + (\log n_i)^{-c})$ and counting lower bound $Q(x) \ge (\log x)^{1 + c}$ for some $c > 0$.
2. **J.-L. Nicolas (1971)**, *Répartition des nombres hautement composés de Ramanujan*, *Canad. J. Math.* **23**, 116–130 (`[Ni71]`): superior highly composite benefit bounds and counting upper bound $Q(x) \le (\log x)^C$ for some $C > 0$, resolving Erdős's 1944 question negatively under both equivalent universal formulations (`erdos_381_neg`: $\neg \forall k \ge 1,\ \exists c_k > 0,\ \forall^\infty x,\ c_k(\log x)^k \le Q(x)$, and `erdos_381_neg_monic`: $\neg \forall k \ge 1,\ \forall^\infty x,\ (\log x)^k \le Q(x)$).
3. **A. Bouchelaghem, Y. He, Y. Li, and Q. Wu (2024)**, *On the linear independence measures of logarithms of rational numbers. II*, *J. Korean Math. Soc.* **61** (2), 293–307 (`[BHLW24]`): explicit real Padé integral construction ($a = 3, m = 1$ on $[35, 40]$ and $[40, 42]$), adapted in `Erdos381/Log2Log3Measure.lean` via even half-degrees $n = 4m$, an elementary real-variable binomial residue bound at $R = 14$, and a two-index piecewise rational shift $m' = \lceil \tfrac{21}{20} m \rceil$ to prove $|v \log_2(3/2) - u| \ge c_1 v^{-6}$ without Baker theory, complex contours, or Hata determinants.
4. **G. Hoheisel (1930)**, *Primzahlprobleme in der Analysis*, *Sitzungsber. Preuss. Akad. Wiss., Phys.-Math. Kl.* (1930), 580–588 ([zbMATH / JFM `56.0172.02`](https://zbmath.org/56.0172.02)): unconditional existence of primes in short intervals $(y, y + y^{\tau_0}]$ for a fixed $\tau_0 \in (0, 1)$, proved from scratch via Littlewood's zero-free region and Carlson's $L^2$ zero-density theorem for $\zeta(s)$.

## Module Layout & Verification Status (`24,045` Lines Across `12` Modules; `0` `sorry`s in `Solution.lean` & All Proof Modules, `0` `native_decide`)

| Module | Lines | Status | Mathematical Content |
| :--- | :---: | :---: | :--- |
| `Challenge.lean` | `129` | **Challenge spec (`7` target `sorry`s, `0` in defs)** | Stock-Mathlib existential challenge specification in `namespace Erdos381Challenge` (`erdos_pointwise_next_hcn_gap`, `erdos_1944_lower_bound`, `nicolas_1971_upper_bound`, `jsp_000315_highly_composite_growth`, `jsp_000315_highly_composite_growth_nat`, `erdos_381_neg`, `erdos_381_neg_monic`), with `7` deliberate `lake comparator` challenge `sorry` placeholders. |
| `Solution.lean` | `145` | **`0` `sorry`s** | Palomar solution module discharging all seven `Challenge.lean` statements unconditionally (`comparator.json`). |
| `Erdos381.lean` | `25` | **`0` `sorry`s** | Top-level library entrypoint re-exporting all eight `Erdos381/*` proof modules. |
| `Erdos381/Basic.lean` | `1,556` | **`0` `sorry`s** | Core definitions (`IsHighlyComposite`, `highlyCompositeCount`, `Nat.divisors.card` & `Finset.Icc` equivalences), divisor-record projection, prime-swap divisor identities, exponent monotonicity, primorial divisibility, and Erdős (1944) Lemmas 1–3. |
| `Erdos381/AnalyticTools.lean` | `1,186` | **`0` `sorry`s** | Dirichlet Diophantine approximation, Chebyshev dyadic prime bounds, and Ramanujan–Nicolas superior highly composite envelope (`superiorHCN`, `optExp`, `localGain`, `benefit`). |
| `Erdos381/Log2Log3Measure.lean` | `2,371` | **`0` `sorry`s** | Adapted Bouchelaghem–He–Li–Wu (2024) real-variable Padé proof of polynomial irrationality measure for $\log_2(3/2)$ (`irrationality_measure_log2_three_halves`, exponent $6$). |
| `Erdos381/LowerBound.lean` | `1,018` | **`0` `sorry`s** | Erdős (1944) dual prime-swap divisor gain (`3^s ≠ 2^(t+s)`), disjoint-block short-interval prime clusters, pointwise successor gap $n_{i+1} \le n_i(1 + (\log n_i)^{-c})$ ($c = (1 - \tau_0)/12$), and counting lower bound $Q(x) \ge (\log x)^{1+c}$ ($c = (1 - \tau_0)/24$). |
| `Erdos381/UpperBound.lean` | `3,505` | **`0` `sorry`s** | Nicolas (1971) Propositions 2–6, finite tie-toggling zero-benefit anchor `exists_zeroBenefit_for_divisor_target` (handling simultaneous prime ties without the Six Exponentials Theorem), continued-fraction-free Dirichlet benefit mesh, and Theorems 1, 3, and 4 ($Q(x) \le (\log x)^C$ with $C = C_{\mathrm{band}} + 2$, $C_{\mathrm{band}} = k' + 4 \log 3 + 1$). |
| `Erdos381/HoheiselZFR.lean` | `5,249` | **`0` `sorry`s** | Kusmin–Landau + $k$-fold Weyl–van der Corput exponential sum bounds, Landau–Blaschke–`BorelCaratheodory` logarithmic-derivative decomposition, and Littlewood's zero-free region (`littlewood_zero_free_region`). |
| `Erdos381/HoheiselZeroDensity.lean` | `4,858` | **`0` `sorry`s** | 4th-order Euler–Maclaurin continuation on $\operatorname{Re}(s) > -3$, zero-avoiding horizontal/vertical cuts, Möbius-mollified $L^2$ rectangle Cauchy estimates, and Carlson's zero-density theorem (`carlson_zero_density`). |
| `Erdos381/Hoheisel.lean` | `3,891` | **`0` `sorry`s** | Entire cubic B-spline Mellin smoothing kernel, `dslope` rectangle residue extraction, unconditional proof of `hoheisel_short_interval_primes` ($\tau_0 = 1 - \min(1/16, c_{\mathrm{ZFR}} / (12(A_{\mathrm{Carl}} + 6)))$), and unconditional top-level Erdős (1944) + Nicolas (1971) theorems. |
| `Audit.lean` | `112` | **`0` `sorry`s** | Intra-repository elaboration-time `Lean.collectAxioms` audit (`lake build Audit`) checking that 37 core `Erdos381.*` and `Erdos381Challenge.*` (`Solution.lean`) theorems use only `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` custom axioms, `0` `Lean.ofReduceBool`). |

## Building & Multi-Kernel Verification

- **Palomar official mechanical verification (`PalomarSubmission` workflow `50507811807`, submission `jrcezqt8gj0r`):**
  Palomar's CI verified commit `02a1870e2cd45846315ddce633f176a27f5c58ef` under `bubblewrap` `v0.12.0` against `Challenge.lean`, `Solution.lean`, and `comparator.json` on `leanprover/lean4:v4.36.0` across **three distinct proof-kernel implementations**: Lean `4.36.0`'s default C++ kernel, `nanoda_bin` bundled with `leanprover/lean4:v4.36.0`, and Palomar's separately maintainer-pinned **`con-ron` release binary from Lean `v4.37.0-rc2`** (`con-ron --jobs=2 --verified`, `accepted 73245 declarations (--verified)`, `EXIT 0`). An earlier Palomar workflow run (`50407462039`, submission `3stntmp35kme`) verified the pre-polish documentation revision `df8f618ccf9eb6039b2b2c75bbd14b88054ee990` under the same three-kernel setup.
- **Metadata, source hygiene, build, and standalone C++ kernel replay (Linux or macOS):**
  ```bash
  ruby scripts/validate-formalization.rb formalization.yaml
  python3 scripts/check-lean-sources.py
  lake exe cache get
  LEAN_NUM_THREADS=2 lake build
  lake env leanchecker --fresh Solution
  ```
- **Local Lean `4.36.0`-bundled 3-kernel `lake comparator` replay (Linux with `bubblewrap` `bwrap` installed):**
  ```bash
  LEAN_NUM_THREADS=2 ./scripts/verify-comparator.sh
  ```
  `./scripts/verify-comparator.sh` verifies `bwrap` availability, registers the **`nanoda_bin` and `con-ron` binaries bundled with the repository's `leanprover/lean4:v4.36.0` toolchain** in a temporary Comparator config, and runs `lake comparator --config "$config"` under `bwrap`. Note that this local script uses Lean `4.36.0`'s bundled `con-ron` rather than Palomar's separately pinned Lean `v4.37.0-rc2` `con-ron` release binary.
- **Separate author-run local replay & external `leanexport` checkers (Ubuntu 24.04, `leanprover/lean4:v4.36.0`, `bubblewrap 0.9.0`, commit `f31d16831964a8589435bd771a261e262c4b1e76`):**
  On the initial `v1.0.0-jsp5855` proof commit `f31d16831964a8589435bd771a261e262c4b1e76` (whose Lean declarations, definitions, and proof terms are identical to `df8f618ccf9eb6039b2b2c75bbd14b88054ee990` and `02a1870e2cd45846315ddce633f176a27f5c58ef`), the authors ran `./scripts/verify-comparator.sh` with Lean `4.36.0`'s bundled `con-ron` (`73,241` declarations) and `nanoda_bin`, Lean `4.36.0`'s two standalone C++ `.olean` replay modes (`lake env leanchecker --fresh Solution` and `leanchecker-paranoid`), and exported the `Solution` declaration cone via `leanexport` (`lean4export 3.1.0` NDJSON) to check it independently with `con-leche --verified --jobs=4` (`73,237` declarations) and `lean4lean --import` (`73,238` declarations) — covering **five distinct kernel implementations** (`Lean`'s C++ kernel, `con-ron`, `nanoda_bin`, `con-leche`, and `lean4lean`) in total.

See [`PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md`](./PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md) and [`blueprint/FULL_PROOF_BLUEPRINT.md`](./blueprint/FULL_PROOF_BLUEPRINT.md) for the mathematical exposition and audited Lean witnesses. The companion script [`blueprint/verify_bounds.py`](./blueprint/verify_bounds.py) provides auxiliary sanity checks (exact `Fraction` denominator-clearing checks for $m = 1, \dots, 5$ and exact integer DP enumeration of highly composite numbers $\le 10^{13}$, together with 340-digit `Decimal` series tolerance checks, $0.001$-step rational-grid sampling of $g(y)$, and floating-point exponent estimates); all interval-wide inequalities and asymptotic bounds are certified by the Lean proofs themselves.
