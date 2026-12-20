# Two-Sided Power-of-Logarithm Growth of Ramanujan's Highly Composite Numbers: Public Mathematical Exposition, Short-Interval Prime Obstruction Analysis, and Multi-Kernel Specification Audit (`JSP-000315` / Erdős Problem #381)

**Authors:** Tyler Wildberger ([ORCID: `0009-0004-8896-0539`](https://orcid.org/0009-0004-8896-0539)) and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*, [ORCID: `0009-0007-0497-5998`](https://orcid.org/0009-0007-0497-5998))[^funding]  
**Problem Identifiers:** [`JSP-000315`](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0301-0400.md#JSP-000315) · [Erdős Problem #381](https://www.erdosproblems.com/381) · OEIS [A002182](https://oeis.org/A002182)  
**Primary Mathematical Sources Audited, Adapted & Formalized:**
1. **P. Erdős (1944)**, *"On highly composite numbers"*, *Journal of the London Mathematical Society* **19** (1944), 130–133 (`[Er44]`) — proves $n_{i+1} \le n_i\bigl(1 + (\log n_i)^{-c}\bigr)$ and $Q(x) \ge (\log x)^{1 + c}$ for a constant $c > 0$, and asks whether $Q(x) > (\log x)^k$ (equivalently, $Q(x) \gg_k (\log x)^k$) holds eventually for every $k \ge 1$.
2. **J.-L. Nicolas (1971)**, *"Répartition des nombres hautement composés de Ramanujan"*, *Canadian Journal of Mathematics* **23** (1971), 116–130 (`[Ni71]`) — proves $Q(x) \le (\log x)^C$ for a finite constant $C > 1$, resolving Erdős's 1944 question negatively.
3. **A. Bouchelaghem, Y. He, Y. Li, and Q. Wu (2024)**, *"On the linear independence measures of logarithms of rational numbers. II"*, *Journal of the Korean Mathematical Society* **61** (2024), no. 2, 293–307 (`[BHLW24]`, `https://doi.org/10.4134/JKMS.j230159`) — constructs explicit 1D real Padé integrals on $[35, 40]$ and $[40, 42]$ yielding an effective polynomial linear independence measure for $(1, \log(4/3), \log(9/8))$.
4. **G. Hoheisel (1930)**, *"Primzahlprobleme in der Analysis"*, *Sitzungsberichte der Preussischen Akademie der Wissenschaften, Physikalisch-Mathematische Klasse* (1930), 580–588 (`[Ho30]`, [zbMATH / JFM `56.0172.02`](https://zbmath.org/56.0172.02)) — proves the existence of primes in short intervals $(y, y + y^{\tau_0}]$ for a fixed exponent $\tau_0 < 1$.

**Formalization Toolchain & Verification Regime:** `leanprover/lean4:v4.36.0` + stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `24,045` lines across `12` Lean modules; **`0` `sorry`s in `Solution.lean` and all proof/audit modules** (`Challenge.lean` contains only the `7` intentional Palomar `lake comparator` challenge target `sorry` placeholders and `0` `sorry`s in definitions), **`0` custom axioms**, **`0` unproved hypotheses**, **`0` `native_decide` (`Lean.ofReduceBool`)**, standard axioms `{propext, Classical.choice, Quot.sound}` only; mechanically verified by Palomar's `lake comparator` pipeline in `PalomarSubmission` workflow `50507811807` (submission `jrcezqt8gj0r`, commit `02a1870e2cd45846315ddce633f176a27f5c58ef`, following earlier workflow `50407462039` on pre-polish commit `df8f618ccf9eb6039b2b2c75bbd14b88054ee990`) across **3 distinct kernels** (Lean `4.36.0`'s default C++ kernel, `nanoda_bin` from `leanprover/lean4:v4.36.0`, and Palomar's separately pinned **`con-ron` release binary from Lean `v4.37.0-rc2`**), and separately replayed locally by the authors on initial proof commit `f31d16831964a8589435bd771a261e262c4b1e76` (identical Lean proof terms) across Lean `4.36.0`'s bundled `con-ron` and `nanoda_bin`, Lean `4.36.0`'s two standalone C++ `.olean` replay modes (`leanchecker --fresh`, `leanchecker-paranoid`), and two additional external `lean4export 3.1.0` NDJSON checkers (`con-leche`, `lean4lean`), covering **5 distinct proof-kernel implementations** in total.

[^funding]: This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).

---

## Attribution, Scope, and Provenance Summary (MathDB Exposition Standard)

In accordance with the **Justin Sun Prize × MathDB** exposition guidelines, this companion document explicitly separates classical theorems in the literature from the structural analyses, elementary algebraic bypasses, and clean-room Lean 4.36.0 formalization contributions of the present authors:

| Component | Attribution | Status & Verification Record |
| :--- | :--- | :--- |
| Definition of highly composite numbers and superior highly composite numbers $N_\varepsilon = \prod_p p^{\lfloor (p^\varepsilon - 1)^{-1} \rfloor}$; dyadic lower bound $Q(x) \ge \lfloor \log_2 x \rfloor + 1$ | S. Ramanujan (*Proc. London Math. Soc.* (2) **14** (1915), 347–409) | Classical; formalized unconditionally in `Erdos381/Basic.lean` and `Erdos381/AnalyticTools.lean`. |
| Consecutive highly composite gap $n_{i+1} \le n_i(1 + (\log n_i)^{-c})$ and lower bound $Q(x) \ge (\log x)^{1+c}$ ($c > 0$) via dual two-scale prime swaps and Hoheisel short-interval primes | P. Erdős (*J. London Math. Soc.* **19** (1944), 130–133) | Classical; formalized unconditionally in `Erdos381/LowerBound.lean` + `Erdos381/Hoheisel.lean`. |
| Superior highly composite benefit-deficit calculus and upper bound $Q(x) \le (\log x)^C$, refuting $\forall k \ge 1,\ Q(x) \gg_k (\log x)^k$ | J.-L. Nicolas (*Canad. J. Math.* **23** (1971), 116–130) | Classical; formalized unconditionally in `Erdos381/UpperBound.lean` + `Erdos381/Hoheisel.lean`. |
| Explicit 1D real Padé integral construction ($a = 3, m = 1$ on $[35, 40]$ and $[40, 42]$) for polynomial linear independence measures of $(1, \log(4/3), \log(9/8))$ | A. Bouchelaghem, Y. He, Y. Li, and Q. Wu (*J. Korean Math. Soc.* **61** (2) (2024), 293–307) | Adapted (`relationship: adapts`) in `Erdos381/Log2Log3Measure.lean` to prove $\bigl|v \log_2(3/2) - u\bigr| \ge c_1 v^{-6}$. |
| Short-interval prime existence $\pi(y + y^{\tau_0}) - \pi(y) \ge 1$ ($\tau_0 < 1$) via Littlewood's zero-free region and Carlson's $L^2$ zero-density theorem | J. E. Littlewood (1924), F. Carlson (1920), G. Hoheisel (1930) | Classical; formalized unconditionally from scratch on stock Mathlib in `Erdos381/HoheiselZFR.lean`, `Erdos381/HoheiselZeroDensity.lean`, and `Erdos381/Hoheisel.lean`. |
| Even half-degree ($n = 4m$) real-binomial ($R = 14$) and two-index piecewise rational shift ($m' = \lceil \tfrac{21}{20} m \rceil$) specialization of `[BHLW24]`, finite tie-toggling zero-benefit anchor handling arbitrary simultaneous prime ties without the Six Exponentials Theorem, cubic B-spline Mellin + `dslope` contour architecture for Hoheisel, and `24,045`-line Lean 4.36.0 formalization (`0` `sorry`s in `Solution.lean` and all proof modules) | **T. Wildberger & A. Sood** (The Hebrew University of Jerusalem, 2026) | Verified by Palomar workflow `50507811807` (commit `02a1870e2cd45846315ddce633f176a27f5c58ef`, including pinned Lean `v4.37.0-rc2` `con-ron`) and author-run Lean `4.36.0` + `lean4export 3.1.0` replays on `f31d16831964a8589435bd771a261e262c4b1e76` across 5 distinct kernel implementations (`EXIT 0`), with auxiliary sanity checks in [`blueprint/verify_bounds.py`](./blueprint/verify_bounds.py). |

---

## 1. From Ramanujan (1915) to Erdős (1944) and Nicolas (1971): Why $Q(x)$ Grows Like a Fractional Power of $\log x$

### 1.1 Ramanujan's Highly Composite Numbers and the Dyadic Baseline $Q(x) \gg \log x$

Following Ramanujan (1915), a positive integer $n \ge 1$ is **highly composite** if its divisor count $\tau(n) = \sigma_0(n) = |\{d \in \mathbb{N} : d \mid n\}|$ strictly exceeds that of every smaller positive integer:

$$\operatorname{IsHighlyComposite}(n) \;\iff\; 1 \le n \;\land\; \forall m \in \{1, \dots, n - 1\},\quad \tau(m) < \tau(n).$$

Writing $n = \prod_p p^{\kappa_p}$ in prime factorization, $\tau(n) = \prod_p (\kappa_p + 1)$. Two elementary structural properties govern all highly composite numbers (`Erdos381/Basic.lean`):

1. **Exponent Antitonicity (`factorization_anti_of_isHighlyComposite`):** Whenever $p < q$ are primes, $v_p(n) \ge v_q(n)$; otherwise swapping the exponents of $p$ and $q$ produces a strictly smaller integer $m < n$ with identical divisor count $\tau(m) = \tau(n)$. Consequently, the prime support of $n > 1$ is an unbroken initial segment of primes $\{2, 3, 5, \dots, P\}$ where $P = \operatorname{maxPrimeFac}(n)$, so the primorial $P\# = \prod_{p \le P} p$ divides $n$, forcing $P \asymp \log n$ by Chebyshev's $\vartheta(P) \asymp P$ estimate (**Erdős 1944, Lemma 1**).
2. **Ramanujan's Dyadic Doubling Step (`exists_highlyComposite_Ioc_two_mul`):** For any highly composite $n \ge 1$, $\tau(2n) > \tau(n)$ (since $v_2(2n) = v_2(n) + 1$ increases the factor $(v_2(n) + 1) \mapsto (v_2(n) + 2)$). Taking the *least* positive integer $n_1$ satisfying $\tau(n_1) \ge \tau(2n)$ (`leastDivisorRecord`) yields a highly composite successor $n < n_1 \le 2n$. Iterating from $1$ gives at least one highly composite number in every dyadic block $(2^{k-1}, 2^k]$, hence the elementary baseline
   $$Q(x) \;:=\; \bigl|\{n \le x : \operatorname{IsHighlyComposite}(n)\}\bigr| \;\ge\; \lfloor \log_2 x \rfloor + 1.$$

### 1.2 Why Single-Scale Prime Swaps Fail, and How Erdős's Dual Two-Scale Swap Breaks the $\log x$ Barrier

To beat $Q(x) \gg \log x$ and prove $Q(x) \ge (\log x)^{1 + c}$, Erdős (`[Er44]`) needed to show that consecutive highly composite numbers satisfy a **sub-constant relative gap**:

$$n_{i+1} \;\le\; n_i\bigl(1 + (\log n_i)^{-c}\bigr) \qquad (c > 0).$$

Once every highly composite number $n \in (\sqrt{x}, x]$ has a highly composite successor within multiplicative ratio $1 + (\log n)^{-c} \le \exp\bigl((\log n)^{-c}\bigr)$, covering the logarithmic interval $(\frac{1}{2}\log x, \log x]$ of length $\frac{1}{2}\log x$ requires at least $\gg (\log x)^{1 + c}$ steps (`erdos_1944_lower_bound_of_shortInterval`).

A natural first attempt at constructing $m \in \bigl(n,\, n(1 + (\log n)^{-c})\bigr]$ with $\tau(m) > \tau(n)$ is to work purely among primes near the top prime $P \asymp \log n$, where **Lemma 2** (`eventually_erdos_lemma_two`) guarantees $v_p(n) = 1$ for all primes $p \in (P/2, P]$. However, any homogeneous degree-$0$ perturbation at a single scale $P$ **provably fails**:
- Promoting $k_1$ existing exponent-$1$ primes ($1 \to 2$, multiplying $\tau$ by $(3/2)^{k_1}$), adjoining $k_2$ fresh primes $> P$ ($0 \to 1$, multiplying $\tau$ by $2^{k_2}$), and dropping $k_1 + k_2$ exponent-$1$ primes ($1 \to 0$, multiplying $\tau$ by $(1/2)^{k_1 + k_2}$) preserves total degree in $P$ while multiplying $\tau(n)$ by
  $$\left(\frac{3}{2}\right)^{k_1} \cdot 2^{k_2} \cdot \left(\frac{1}{2}\right)^{k_1 + k_2} \;=\; \left(\frac{3}{4}\right)^{k_1} \;\le\; 1!$$

Erdős overcame this single-scale barrier by coupling **two multiplicative prime scales** inside $n$:
1. **Top Exponent-$1$ Cutoff $P = \operatorname{maxPrimeFac}(n) \asymp \log n$:** Primes $\le P$ near $P$ have $v_p(n) = 1$ (so dropping $p$ multiplies $\tau$ by $1/2$), while primes $> P$ near $P$ have $v_P'(n) = 0$ (so adjoining $P'$ multiplies $\tau$ by $2$).
2. **Top Exponent-$2$ Cutoff $q$ (largest prime with $v_q(n) \ge 2$, where Lemma 3 shows $P^{1/2} \ll q \ll P^{2/3}$):** Primes $\le q$ near $q$ have $v_{q'}(n) = 2$ (dropping $1$ copy $2 \to 1$ multiplies $\tau$ by $2/3$), while primes $> q$ near $q$ have $v_{Q'}(n) = 1$ (promoting $1 \to 2$ multiplies $\tau$ by $3/2$).

Now apply Dirichlet's pigeonhole theorem (`dirichlet_approx_pos_nat_le_self`) to the irrational-like log-ratio $\delta := \frac{\log q}{\log P}$ to find integers $s \ge 1$ and $t \ge 1$ ($s \le P^\alpha$) with $\bigl|s \log q - t \log P\bigr| \ll P^{-\alpha} \log P$, i.e., $q^s \approx P^t$ up to relative error? Even better: construct **two complementary candidate swaps**:
- **Swap 1 ($m_1$):** Drop $s$ primes $\le q$ ($2 \to 1$, factor $(2/3)^s$) and adjoin $t$ primes $> P$ ($0 \to 1$, factor $2^t$), changing $\tau$ by $(2/3)^s \cdot 2^t = \frac{2^{t+s}}{3^s}$;
- **Swap 2 ($m_2$):** Drop $t$ primes $\le P$ ($1 \to 0$, factor $(1/2)^t$) and promote $s$ primes $> q$ ($1 \to 2$, factor $(3/2)^s$), changing $\tau$ by $(1/2)^t \cdot (3/2)^s = \frac{3^s}{2^{t+s}}$!

Notice the arithmetic miracle formalized in **`dual_swap_strict_divisor_gain`** (`Erdos381/LowerBound.lean` `L171`):

$$\frac{\tau(m_1)}{\tau(n)} \cdot \frac{\tau(m_2)}{\tau(n)} \;=\; \frac{2^{t+s}}{3^s} \cdot \frac{3^s}{2^{t+s}} \;=\; 1, \qquad\text{and}\qquad 3^s \;\neq\; 2^{t+s} \quad (\forall s \ge 1)\text{ by unique prime factorization!}$$

Because $3^s$ is odd and $2^{t+s}$ is even, **neither ratio can equal $1$**, so **strictly one of $\tau(m_1), \tau(m_2)$ is $> \tau(n)$**! Whichever branch increases $\tau$ uses short-interval primes slightly *above* its target scale against primes slightly *below* its dropped scale so that $1 < m_j / n \le 1 + (\log n)^{-c}$, forcing the next highly composite number into $\bigl(n,\, n(1 + (\log n)^{-c})\bigr]$.

### 1.3 Why $Q(x) \le (\log x)^C$: Ramanujan–Nicolas Superior Envelopes and Padé Repulsion on $\log_2(3/2)$

Why doesn't Erdős's prime-swap mechanism produce $(\log x)^k$ highly composite numbers for arbitrarily large $k$? In 1915, Ramanujan introduced the **Lagrangian relaxation** of maximizing $\log \tau(n) - \varepsilon \log n$ over all $n \ge 1$ for each slope parameter $\varepsilon > 0$. Because both $\log \tau(n)$ and $\log n$ split additively over primes,

$$\log \tau(n) - \varepsilon \log n \;=\; \sum_{p \text{ prime}} \Bigl(\log\bigl(v_p(n) + 1\bigr) - \varepsilon\, v_p(n) \log p\Bigr),$$

each prime $p$ attains its maximum independently at the **superior highly composite exponent**

$$a_p(\varepsilon) \;:=\; \left\lfloor \frac{1}{p^\varepsilon - 1} \right\rfloor \qquad\Longrightarrow\qquad N_\varepsilon \;:=\; \prod_{p} p^{a_p(\varepsilon)} \quad (\text{a finite product since } a_p(\varepsilon) = 0 \text{ for } p \ge 2^{1/\varepsilon}).$$

For every $n \ge 1$, define its **benefit deficit** relative to $N_\varepsilon$ (`Erdos381/AnalyticTools.lean` `L850–L975`):

$$B_\varepsilon(n) \;:=\; \bigl(\log \tau(N_\varepsilon) - \varepsilon \log N_\varepsilon\bigr) - \bigl(\log \tau(n) - \varepsilon \log n\bigr) \;=\; \sum_{p} b_{\varepsilon, p}\bigl(v_p(n)\bigr) \;\ge\; 0.$$

Whenever $n$ is highly composite and $\tau(N_\varepsilon) \ge \tau(n)$ (or when $n$ lies in the divisor band between zero-benefit superior envelope checkpoints $N$ and $N'$), we must have $n \le N'$, which caps $n$'s benefit deficit $B_\varepsilon(n) \le \varepsilon \log(N'/N)$ (**Nicolas 1971, Propositions 2–5**).

Nicolas's upper bound (`Erdos381/UpperBound.lean`, `3,505` lines) rests on a striking tension between **large primes** and the **two smallest primes $p = 2, 3$**:
- As $\varepsilon$ decreases continuously, the threshold $x_\varepsilon := 2^{1/\varepsilon}$ sweeps across primes. Between nearby parameters, short-interval prime density limits how far $\varepsilon$ can drift without accumulating large benefit loss across primes $p \in (x_\varepsilon^{1/2}, x_\varepsilon]$.
- Meanwhile, at $p = 2$ and $p = 3$, the jump thresholds where $(2^\varepsilon - 1)^{-1} \in \mathbb{N}$ and $(3^\varepsilon - 1)^{-1} \in \mathbb{N}$ nearly collide are governed by rational approximations $\frac{u}{v}$ to $\frac{\log(3/2)}{\log 2} = \log_2(3/2)$!
- If $\log_2(3/2)$ had Liouville-type super-polynomial rational approximations, $p = 2$ and $p = 3$ could simultaneously hover arbitrarily close to tie-points, creating exponentially large zero-benefit plateaus of candidate highly composite numbers!
- Using **polynomial Diophantine repulsion** $\bigl|v \log_2(3/2) - u\bigr| \ge c_1 v^{-6}$, at most *one* very small prime can sit near an exponent jump at a time, while primes away from their jump pay quadratic convexity cost $\gg \varepsilon$, capping the number of surviving highly composite candidates in each divisor band by a fixed polynomial in $\log x$ and hence $Q(x) \le (\log x)^C$ (**Nicolas 1971, Theorem 4**).

---

## 2. Three Non-Trivial Formalization Obstructions and Our Stock-Mathlib Mathematical Solutions

```mermaid
flowchart TD
    subgraph L1["Pillar 1: Adapted BHLW (2024) Diophantine Repulsion (Log2Log3Measure.lean, 2,371 lines)"]
        PADE["Adapted Bouchelaghem-He-Li-Wu (2024) Real Pade Integrals on [35, 40] & [40, 42] (n = 4m)"]
        REP["irrationality_measure_log2_three_halves: |v * log_2(3/2) - u| >= c_1 / v^6"]
        PADE --> REP
    end

    subgraph L2["Pillar 2: Unconditional Hoheisel Engine (HoheiselZFR + HoheiselZeroDensity + Hoheisel, 13,998 lines)"]
        ZFR["k-Fold Weyl-van der Corput + Landau-Borel-Caratheodory -> littlewood_zero_free_region"]
        CARL["4th-Order Euler-Maclaurin + Moebius Mollifier L^2 -> carlson_zero_density"]
        MEL["Cubic B-Spline Mellin Kernel + dslope Strip Residue -> hoheisel_short_interval_primes"]
        ZFR --> MEL
        CARL --> MEL
    end

    subgraph L3["Pillar 3: Two-Sided HCN Synthesis (Basic + AnalyticTools + LowerBound + UpperBound, 7,265 lines)"]
        ER44["Erdos 1944 Dual Prime-Swap (3^s != 2^(t+s)) -> erdos_1944_lower_bound: Q(x) >= (log x)^(1+c)"]
        NI71["Finite Tie-Toggling Anchor + Benefit Mesh -> nicolas_1971_upper_bound: Q(x) <= (log x)^C"]
        MAIN["Challenge.lean & Solution.lean: Full Two-Sided JSP-000315 & Negative Resolution of Erdos #381"]
        MEL --> ER44 --> MAIN
        MEL --> NI71
        REP --> NI71 --> MAIN
    end
```

### 2.1 Obstruction 1 — Why the Formalized Prime-Swap Step Requires Classical Short-Interval Prime Input (Hoheisel 1930)

When planning `JSP-000315`, one might hope to formalize Erdős's 4-page 1944 paper `[Er44]` using only elementary Bertrand/Chebyshev bounds $\pi(2y) - \pi(y) \gg y/\log y$ or stock Mathlib's Wiener–Ikehara `WeakPNT` ($\pi(y) \sim y/\log y$). However, Erdős's two-scale prime-swap step (and Nicolas's comparison-number mesh in Theorem 1) requires primes in polynomial-width short intervals at two multiplicatively coupled scales, which is why Erdős explicitly invoked Hoheisel (1930) / Ingham (1937) in Footnote `§` on p. 130 of `[Er44]`:

- **Multiplicative Coupling of Superior Thresholds:** On a superior highly composite number $n = N_\varepsilon$ with largest prime $P \approx 2^{1/\varepsilon} \asymp \log n$, *every* exponent-transition cutoff $q_k$ (the largest prime with $v_q(n) \ge k$) is locked to
  $$q_k \;\approx\; \bigl(1 + \tfrac{1}{k}\bigr)^{1/\varepsilon} \;\approx\; P^{\log_2(1 + 1/k)} \qquad (k = 1, 2, 3, \dots).$$
- **Relative Gap Precision vs. Short-Interval Prime Width:** To achieve $m_j / n \le 1 + (\log n)^{-c} = 1 + P^{-c}$ in the formalized prime-swap perturbation (`Erdos381/LowerBound.lean`), the prime clusters selected near $P$ and near $q = q_2 \approx P^{\log_2(3/2)} \approx P^{0.585}$ must simultaneously lie inside relative windows of width $O(P^{-c})$, i.e., short intervals $(P,\, P + P^{\tau_0}]$ and $(q - q^{\tau_0},\, q]$ with a fixed exponent $\tau_0 < 1$.
- **Why Global Asymptotics (`WeakPNT` / Chebyshev) Do Not Supply This Input:** Global prime-counting asymptotics of the form $\pi(y) \sim y / \log y$ (or Chebyshev dyadic bounds) guarantee primes only on intervals of linear width $\varepsilon y$ and do not by themselves rule out wider local prime-free gaps around specific coupled scales $(y,\, y^{\log_2(3/2)})$ — a standard distinction in multiplicative number theory motivated by Beurling generalized prime systems (`[Be37]`), where $\pi_{\mathcal{P}}(y) \sim y/\log y$ does not automatically enforce polynomial-width short-interval existence (note that we invoke this strictly as motivation for why the formalized prime-swap step needs classical short-interval prime input, and do not claim or prove a Beurling generalized-prime counterexample for the divisor-record counting function $Q(x)$).

Rather than leaving `ShortIntervalPrimeHypothesis` as an unproved assumption, we formalized **Hoheisel's (1930) Short-Interval Prime Theorem completely from scratch** in `13,998` lines of stock-Mathlib Lean 4.36.0 (`HoheiselZFR.lean` + `HoheiselZeroDensity.lean` + `Hoheisel.lean`):
1. **Littlewood's Zero-Free Region (`littlewood_zero_free_region`, `HoheiselZFR.lean` `L5101`):** Proves $\zeta(\beta + i\gamma) \neq 0$ for $|\gamma| \ge 16$ and $\beta > 1 - c_{\mathrm{ZFR}} \frac{\log\log |\gamma|}{\log |\gamma|}$ via Kusmin–Landau and $k$-fold Weyl–van der Corput exponential-sum differencing (`weyl_iterated_bound`, `van_der_corput_kth_deriv`) paired with Landau's Blaschke-product + `BorelCaratheodory` logarithmic-derivative inequality (`landau_logDeriv_decomposition`). Notice that the simpler de la Vallée Poussin region $1 - c/\log|\gamma|$ is *insufficient* for Hoheisel with exponent $4(1 - \sigma)$ in Carlson's bound because $(T^4/y)^{c/\log T} = e^{O(1)}$ fails to decay; Littlewood's extra $\log\log |\gamma|$ factor boosts this to $(\log y)^{-\Omega(\frac{c_{\mathrm{ZFR}}}{\delta_0})} \to 0$!
2. **Carlson's $L^2$ Zero-Density Theorem (`carlson_zero_density`, `HoheiselZeroDensity.lean` `L4663`):** Proves $N(\sigma, T) \le C_{\mathrm{Carl}}\, T^{4(1 - \sigma)} (\log T)^{A_{\mathrm{Carl}}}$ uniformly for $\frac{5}{8} \le \sigma \le 1$ and $T \ge 16$ via 4th-order Euler–Maclaurin analytic continuation on $\operatorname{Re}(s) > -3$ (avoiding Gamma/functional-equation overhead) and Gaussian-weighted rectangle Cauchy estimates on $\zeta(s) M_X(s) - 1$ with Möbius mollifier $M_X(s) = \sum_{k \le X} \mu(k) k^{-s}$.
3. **Entire Cubic B-Spline Mellin Kernel & `dslope` Strip Residue Calculus (`hoheisel_short_interval_primes`, `Hoheisel.lean` `L3250`):** Defines the entire kernel
   $$E_\eta(s) \;:=\; \frac{1}{\eta}\operatorname{dslope}\bigl(z \mapsto e^{\eta z},\, 0\bigr)(s), \qquad K_y(s) \;:=\; y^s \bigl(E_\eta(s)\bigr)^4 \qquad \Bigl(\eta = \tfrac{1}{4}\log(1 + y^{\tau_0 - 1})\Bigr).$$
   Expanding $(e^{\eta s} - 1)^4$ evaluates $\frac{1}{2\pi}\int_{\mathbb{R}} K_y(\sigma_1 + it) n^{-(\sigma_1 + it)}\,dt$ cleanly by elementary contour shifting of $e^{az}/z^4$ (zero distributional Fourier inversion needed!) to the nonnegative compactly supported cubic B-spline `bSpline4` on $(y, y + y^{\tau_0})$. Subdividing the zero-avoiding contour box $[\sigma_{\mathrm{half}}, \sigma_1] \times [-T_1, T_1]$ into unit-height strips and factoring `riemannZeta₁` on each strip by iterated `dslope` + Maximum Modulus Principle extracts the pole $K_y(1) \ge y$ minus the zero sum $\sum_\rho K_y(\rho) = o(y)$ with zero meromorphic-residue library dependencies!

### 2.2 Obstruction 2 — Bypassing Baker's Theorem by Adapting Bouchelaghem–He–Li–Wu (2024) Padé Integrals

Stock Mathlib does not contain Baker's theory of linear forms in logarithms. To formalize the polynomial Diophantine repulsion needed in Nicolas's Theorem 1 without external axioms, `Erdos381/Log2Log3Measure.lean` (`2,371` lines) adapts the explicit 1D real Padé integral construction of **Bouchelaghem, He, Li, and Wu (2024)** (`[BHLW24]`, Theorem 3.1 and Corollary 3.3 at $a = 3, m = 1$) for $\theta_1 = \log(4/3) = 2\log 2 - \log 3$ and $\theta_2 = \log(9/8) = 2\log 3 - 3\log 2$, where $v \log(3/2) - u \log 2 = (v - 2u)\theta_1 + (v - u)\theta_2$:

- Specializing `[BHLW24]` to **even half-degrees $n = 4m$** ($m \ge 1$) with kernel polynomial $H(x) := (x - 28)(x - 30)(x - 35)^2(x - 40)(x - 42)$ and integrand $F_{4m}(x) := \frac{H(x)^{2m}}{x^{4m+1}(70 - x)^{4m+1}} > 0$ on $(35, 40) \cup (40, 42)$, rescaling by $x = 70 w$ and multiplying by $D_{4m} Q_{4m}$ with $D_{4m} = \operatorname{lcm}(1, \dots, 4m)$ (bounded via Chebyshev's $\psi$ / `WeakPNT` in stock Mathlib) and $Q_{4m} = 70 \cdot 2^{2m}$ yields simultaneous integer linear forms $I_1(4m) = D_{4m} Q_{4m} \int_{35}^{40} F_{4m}(x)\,dx = r_{4m}\theta_1 - P_{4m}^{(1)} > 0$ and $I_2(4m) = D_{4m} Q_{4m} \int_{40}^{42} F_{4m}(x)\,dx = r_{4m}\theta_2 - \tilde{P}_{4m}^{(2)} > 0$.
- In place of complex steepest-descent contour asymptotics and Hata determinant elimination, our Lean specialization bounds $|r_{4m}|$ by a pure real-variable negative-binomial expansion of $H(x)^{2m}(70 - x)^{-(4m+1)}$ at $R = 14$ ($H(-14)^{2m} / (14^{4m} \cdot 56^{4m+1})$) and brackets $g(y) = \frac{y(y - 25)(y - 49)}{(1225 - y)^2}$ ($y = (x - 35)^2$) by exact rational cubics on $[0, 25]$ and $[25, 49]$ (`nlinarith`), evaluating at the two-index shift $\tilde{m} \in \{m,\, \lceil \tfrac{21}{20} m \rceil\}$ so $q_1 I_1 + q_2 I_2$ cannot cancel at both indices.
- Combining these two-index real Padé forms against any candidate rational approximation $u / v$ to $\log_2(3/2) = \frac{\log(3/2)}{\log 2}$ proves **`irrationality_measure_log2_three_halves`** (`Log2Log3Measure.lean` `L2346`):
  $$\exists c_1 > 0,\quad \forall v \in \mathbb{N}_{\ge 1},\ \forall u \in \mathbb{Z},\qquad \left|v \cdot \frac{\log(3/2)}{\log 2} - u\right| \;\ge\; \frac{c_1}{v^6}.$$

### 2.3 Obstruction 3 — Avoiding the Six Exponentials Theorem (and Unresolved Prime-Tie Questions) via Finite Zero-Benefit Tie-Toggling

In `[Ni71]` §2 (following Alaoglu and Erdős `[AE44]`), Nicolas applies Lang's **Six Exponentials Theorem** to show that at any parameter $\varepsilon > 0$, **at most two primes** can simultaneously sit on an integer exponent boundary $(p^\varepsilon - 1)^{-1} \in \mathbb{N}_{\ge 1}$ (so consecutive superior highly composite numbers differ by a product of at most two primes). Note that this Six-Exponentials bound still permits **two** distinct primes to tie simultaneously, and thus does **not** prove that consecutive superior highly composite numbers differ by a single prime factor: the **Alaoglu–Erdős prime-ratio conjecture** — that consecutive superior highly composite numbers always have prime ratio (which would follow if no two primes ever tied simultaneously, e.g. under the open Four Exponentials Conjecture) — remains **open/unresolved** (`[AE44]`, `[Ni71]` §2, `[Ni88]`). Moreover, formalizing even the two-prime tie bound from the Six Exponentials Theorem would require transcendence machinery outside stock Mathlib — and is **unnecessary for proving the upper bound $Q(x) \le (\log x)^C$**.

In `Erdos381/UpperBound.lean` (`L950–L1180`), our formalized finite-tie argument constructs a valid checkpoint directly **even when multiple primes tie simultaneously**: at *any* critical parameter $\varepsilon > 0$, the set of primes $p_1, \dots, p_k$ ($k \ge 1$) satisfying $(p_j^\varepsilon - 1)^{-1} = m_j \in \mathbb{N}_{\ge 1}$ is finite (every such prime satisfies $p_j \le 2^{1/\varepsilon}$), and toggling any subset $S \subseteq \{p_1, \dots, p_k\}$ from exponent $m_j$ down to $m_j - 1$ changes the local Lagrangian objective $\log(v_p + 1) - \varepsilon v_p \log p$ by **identically zero** (`localGain`):
$$\log(m_j + 1) - \log(m_j) \;=\; \log\!\left(1 + \frac{1}{m_j}\right) \;=\; \log(p_j^\varepsilon) \;=\; \varepsilon \log p_j.$$
Thus **every** intermediate toggle step along $\{p_1, \dots, p_k\}$ produces a **zero-benefit number** (`IsZeroBenefit ε N_*`) while changing $\tau$ by a single-prime factor $\frac{m_j + 1}{m_j} \le 2$. Ordering the discrete set of critical jump parameters and stepping one tied prime at a time constructs, for *every* target divisor level $D \ge 2$, an explicit zero-benefit checkpoint `(ε₀, N_*)` satisfying $\tau(N_*) \le D < 2\tau(N_*)$ (**`exists_zeroBenefit_for_divisor_target`**, `UpperBound.lean` `L1127`) using pure finite combinatorics, regardless of how many primes tie at $\varepsilon_0$.

---

## 3. Specification Integrity Audit (`Challenge.lean`, `Audit.lean`, and Multi-Kernel Verification)

### 3.1 Line-by-Line Anti-Vacuity Audit of `Challenge.lean` (`Erdos381Challenge`)

[`Challenge.lean`](./Challenge.lean) (`129` lines, `namespace Erdos381Challenge`) imports stock `Mathlib` exclusively (`0` project imports, `0` `sorry`s in definitions, and `7` deliberate Palomar `lake comparator` challenge target `sorry` placeholders — all `7` discharged unconditionally with `0` `sorry`s in [`Solution.lean`](./Solution.lean) and `Erdos381/*.lean`) and exposes **both** standard representations of Ramanujan's highly composite numbers so that no encoding choice can hide a subtle edge-case discrepancy:

1. **Zero-Guard at $m = 0$ (Avoiding Vacuous Empty-Set Trap):**  
   In Mathlib, `Nat.divisors 0 = ∅`, so `(0 : ℕ).divisors.card = 0` and `σ 0 0 = 0`. Had `IsHighlyComposite n` omitted `1 ≤ m` (or `0 < m`), `n = 0` would still fail `0 < n`, *and* every `n ≥ 1` would trivially beat `m = 0`, EXCEPT if someone wrote `σ 0 m ≤ ...` or evaluated `ArithmeticFunction` conventions carelessly. Both definitions in `Challenge.lean` enforce strict positivity on `n` and `m`:
   - `IsHighlyComposite (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → σ 0 m < σ 0 n`
   - `IsHighlyCompositeDivisors (n : ℕ) : Prop := 0 < n ∧ ∀ m < n, 0 < m → m.divisors.card < n.divisors.card`
   Moreover, `Erdos381/Basic.lean` (`L94–L115`) kernel-checks the exact OEIS A002182 initial values via `decide`: `¬ IsHighlyComposite 0`, `IsHighlyComposite 1`, `IsHighlyComposite 2`, `¬ IsHighlyComposite 3`, `IsHighlyComposite 4`, `IsHighlyComposite 6`, `IsHighlyComposite 12`, `IsHighlyComposite 24`, `IsHighlyComposite 36`, `IsHighlyComposite 48`, `IsHighlyComposite 60`.
2. **Real-Threshold `Set.ncard` vs. Natural-Threshold `Finset.Icc` Equivalence:**  
   `Challenge.lean` defines both `highlyCompositeCount (x : ℝ) : ℕ := {n : ℕ | IsHighlyComposite n ∧ (n : ℝ) ≤ x}.ncard` (guarded against infinite-set `Set.ncard = 0` collapse by `finite_setOf_isHighlyComposite_le` in `Basic.lean` `L171`, since every highly composite `n` satisfies $1 \le n \le \lfloor x \rfloor_+$) **and** the manifestly computable finite-filter definition
   `highlyCompositeCountNat (x : ℕ) : ℕ := ((Finset.Icc 1 x).filter IsHighlyCompositeDivisors).card`.
   [`Solution.lean`](./Solution.lean) (`L72–L75`) proves `highlyCompositeCountNat x = Erdos381.highlyCompositeCount (x : ℝ)` for every `x : ℕ` and discharges **both** two-sided theorems:
   - `Erdos381Challenge.jsp_000315_highly_composite_growth` (`∀ᶠ x : ℝ in atTop`)
   - `Erdos381Challenge.jsp_000315_highly_composite_growth_nat` (`∀ᶠ x : ℕ in atTop`)
3. **Full Original Scope (`[Er44]` + `[Ni71]` + Equivalent Erdős #381 Negations):**  
   Together with `erdos_pointwise_next_hcn_gap`, `erdos_1944_lower_bound`, `nicolas_1971_upper_bound`, `erdos_381_neg`, and `erdos_381_neg_monic`, the **7** public theorems in `comparator.json` state **existential** constants enforcing `0 < c` and `1 + c ≤ C` (preventing any degenerate $c = 0$ or vacuous existential witness; internally, the Lean proofs instantiate $\tau_0 = 1 - \min(1/16, c_{\mathrm{ZFR}} / (12(A_{\mathrm{Carl}} + 6)))$, $c_{\mathrm{gap}} = (1 - \tau_0)/12$, $c = (1 - \tau_0)/24$, and $C = C_{\mathrm{band}} + 2$ with $C_{\mathrm{band}} = k' + 4 \log 3 + 1$). Note also that under universal quantification over all $k \ge 1$, the positive-constant negation `erdos_381_neg` ($\neg \forall k \ge 1,\ \exists c_k > 0,\ \forall^\infty x,\ c_k(\log x)^k \le Q(x)$) and the monic negation `erdos_381_neg_monic` ($\neg \forall k \ge 1,\ \forall^\infty x,\ (\log x)^k \le Q(x)$) are **equivalent**: taking $c_k = 1$ passes from monic to positive-constant at exponent $k$, while $c_{k+1}(\log x)^{k+1} \le Q(x)$ implies $(\log x)^k \le Q(x)$ once $\log x \ge 1 / c_{k+1}$. Providing both declarations covers both `erdosproblems.com/381`'s asymptotic $Q(x) \gg_k (\log x)^k$ phrasing and Erdős's literal 1944 monic question directly.

### 3.2 Multi-Kernel Verification Manifest (Palomar Workflow `50507811807` vs. Author-Run Lean `4.36.0` Replay & External Checkers)

Within the repository, [`Audit.lean`](./Audit.lean) provides an intra-repository elaboration-time `Lean.collectAxioms` check (`lake build Audit`) verifying inside Lean `4.36.0` that **37** named foundational, Diophantine, ZFR, zero-density, Hoheisel, Erdős (1944), Nicolas (1971), and `Solution.lean` (`Erdos381Challenge.*`) theorems depend exclusively on `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` custom axioms, `0` `Lean.ofReduceBool`). Statement-and-definition parity between `Challenge.lean` and `Solution.lean` and multi-kernel proof replay are verified externally. Below we distinguish **five distinct proof-kernel implementations** from **two standalone C++ `.olean` replay modes**, and we separate Palomar's official CI verification (including its separately pinned Lean `v4.37.0-rc2` `con-ron` release binary) from the authors' local Ubuntu 24.04 (`leanprover/lean4:v4.36.0`, `bubblewrap 0.9.0`) runs:

1. **Palomar Registry Official Mechanical Verification (`PalomarSubmission` Actions run `50507811807`, submission `jrcezqt8gj0r`):**  
   On commit `02a1870e2cd45846315ddce633f176a27f5c58ef` (`checked_at: 2026-12-19T16:02:15Z`), Palomar ran `lake comparator` under `bubblewrap` `v0.12.0` against `Challenge.lean`, `Solution.lean`, and `comparator.json` on `leanprover/lean4:v4.36.0`, verifying challenge provenance and statement/axiom parity and accepting the proof across **3 distinct kernel implementations**: **Lean `4.36.0`'s default C++ kernel** (`Your solution is okay!`), **`nanoda`** (`nanoda_bin` bundled with `leanprover/lean4:v4.36.0`), and Palomar's separately maintainer-pinned **`con-ron` release binary from Lean `v4.37.0-rc2`** (release commit `97c12b4b3a30da846df0acb6ea9bedffa21428ea`, invoked as `con-ron --jobs=2 --verified`, `accepted 73245 declarations (--verified)`, `EXIT 0`). An earlier Palomar workflow run (`50407462039`, submission `3stntmp35kme`, `2026-12-18T23:14:54Z`) verified the pre-polish documentation revision `df8f618ccf9eb6039b2b2c75bbd14b88054ee990` under the same three-kernel configuration.
2. **Separate Author-Run Local Lean `4.36.0` Replay & External `lean4export` Kernels (Ubuntu 24.04, `leanprover/lean4:v4.36.0`, `bubblewrap 0.9.0`, commit `f31d16831964a8589435bd771a261e262c4b1e76`):**  
   Separately from Palomar's CI runs, on the initial `v1.0.0-jsp5855` proof commit `f31d16831964a8589435bd771a261e262c4b1e76` (whose Lean declarations, definitions, and proof terms across `Erdos381/*.lean`, `Challenge.lean`, `Solution.lean`, and `Audit.lean` are unchanged in `df8f618ccf9eb6039b2b2c75bbd14b88054ee990` and `02a1870e2cd45846315ddce633f176a27f5c58ef`), the authors ran `./scripts/verify-comparator.sh` locally (which invokes `con-ron` and `nanoda_bin` bundled with `leanprover/lean4:v4.36.0`, rather than Palomar's pinned Lean `v4.37.0-rc2` `con-ron` binary), executed Lean `4.36.0`'s two standalone C++ `.olean` replay modes, and checked the `leanexport` (`lean4export 3.1.0`) NDJSON declaration export of `Solution` from `f31d16831964a8589435bd771a261e262c4b1e76` against two additional independent external kernels (`con-leche` and `lean4lean`):

| Checker / Kernel | Kernel Implementation & Binary Version | Commit Checked & Verdict |
| :--- | :--- | :--- |
| **Palomar CI `lake comparator` (`Lean 4.36.0`, `nanoda_bin 4.36.0`, pinned `con-ron v4.37.0-rc2`)** | **3 distinct kernels** sandboxed under `bubblewrap v0.12.0`: Lean `4.36.0` default C++ kernel, `leanprover/lean4:v4.36.0` `nanoda_bin`, and Palomar's pinned `con-ron` release from Lean `v4.37.0-rc2` (`97c12b4b3a30da846df0acb6ea9bedffa21428ea`, `--jobs=2 --verified`) | Palomar workflow `50507811807` (`jrcezqt8gj0r`) on commit `02a1870e2cd45846315ddce633f176a27f5c58ef`: `PASS` (`con-ron: accepted 73245 declarations (--verified)`, `nanoda` `EXIT 0`, `Your solution is okay!`); earlier workflow `50407462039` (`3stntmp35kme`) passed on pre-polish commit `df8f618ccf9eb6039b2b2c75bbd14b88054ee990`. |
| **Author local `./scripts/verify-comparator.sh` (`Lean 4.36.0`, bundled `nanoda_bin` & `con-ron 4.36.0`)** | Local `lake comparator` replay under `bubblewrap 0.9.0` using the `nanoda_bin` and `con-ron` binaries bundled with `leanprover/lean4:v4.36.0` (not Palomar's pinned `v4.37.0-rc2` `con-ron`) | Author run on commit `f31d16831964a8589435bd771a261e262c4b1e76`: `LEAN_NUM_THREADS=2 ./scripts/verify-comparator.sh` (`Your solution is okay!`, `73,241` declarations in Lean `4.36.0` `con-ron`, `EXIT 0`). |
| **`leanchecker --fresh`** | **Replay mode** of Lean `4.36.0`'s C++ kernel (fresh `.olean` environment replay) | Author run on commit `f31d16831964a8589435bd771a261e262c4b1e76`: `lake env leanchecker --fresh Solution` (`EXIT 0`, `15.3s`). |
| **`leanchecker-paranoid`** | **Replay mode** of Lean `4.36.0`'s C++ kernel (hardened paranoid declaration/universe/inductive replay) | Author run on commit `f31d16831964a8589435bd771a261e262c4b1e76`: `leanchecker-paranoid` (`EXIT 0`, `14.8s`). |
| **`con-leche`** | **4th distinct kernel implementation** (external verified fold checker backed by `ConLeche.no_proof_of_False` on `lean4export 3.1.0` NDJSON) | Author run on `Solution` NDJSON exported from commit `f31d16831964a8589435bd771a261e262c4b1e76`: `con-leche --verified --jobs=4` (`accepted 73237 declarations (--verified)`, `EXIT 0`, `1m 33.2s`). |
| **`lean4lean`** | **5th distinct kernel implementation** (Carneiro's self-hosted pure-Lean 4 kernel on `lean4export 3.1.0` NDJSON) | Author run on `Solution` NDJSON exported from commit `f31d16831964a8589435bd771a261e262c4b1e76`: `lean4lean --import` (`checked 73238 declarations`, `EXIT 0`, `4m 57.9s`). |

---

## 4. Module-by-Module Formalization Map (`24,045` Lines Across `12` Modules of Lean `v4.36.0`)

| Module | Lines | `sorry` Count | Core Theorems & Mathematical Role |
| :--- | :---: | :---: | :--- |
| [`Challenge.lean`](./Challenge.lean) | `129` | `7` target `sorry`s (`0` in defs) | Stock-Mathlib challenge specification (`7` target theorems in `namespace Erdos381Challenge`, with intentional `lake comparator` challenge placeholders). |
| [`Solution.lean`](./Solution.lean) | `145` | `0` | Unconditional Palomar solution module discharging all `7` `Challenge.lean` theorems (`comparator.json`). |
| [`Erdos381.lean`](./Erdos381.lean) | `25` | `0` | Top-level library module re-exporting all eight `Erdos381/*` proof modules. |
| [`Erdos381/Basic.lean`](./Erdos381/Basic.lean) | `1,556` | `0` | `IsHighlyComposite`, `highlyCompositeCount`, `Nat.divisors.card` & `Finset.Icc` equivalences, divisor-record projection, prime-swap ratios, exponent antitonicity, primorial divisibility, and Erdős (1944) Lemmas 1–3. |
| [`Erdos381/AnalyticTools.lean`](./Erdos381/AnalyticTools.lean) | `1,186` | `0` | Dirichlet simultaneous/rational approximation, Chebyshev prime-interval bounds, and Ramanujan–Nicolas superior highly composite envelope (`superiorHCN`, `optExp`, `localGain`, `benefit`). |
| [`Erdos381/Log2Log3Measure.lean`](./Erdos381/Log2Log3Measure.lean) | `2,371` | `0` | Adapted Bouchelaghem–He–Li–Wu (2024) real-variable Padé proof of `irrationality_measure_log2_three_halves` ($\bigl|v \log_2(3/2) - u\bigr| \ge c_1 v^{-6}$). |
| [`Erdos381/LowerBound.lean`](./Erdos381/LowerBound.lean) | `1,018` | `0` | `ShortIntervalPrimeHypothesis`, disjoint-block prime clusters, `dual_swap_strict_divisor_gain` ($3^s \neq 2^{t+s}$), `erdos_pointwise_next_hcn_gap_of_shortInterval`, and `erdos_1944_lower_bound_of_shortInterval`. |
| [`Erdos381/UpperBound.lean`](./Erdos381/UpperBound.lean) | `3,505` | `0` | Finite tie-toggling `exists_zeroBenefit_for_divisor_target` (valid across simultaneous prime ties without Six Exponentials), continued-fraction-free Dirichlet benefit mesh, and Nicolas (1971) Propositions 2–6 and Theorems 1, 3, and 4 (`nicolas_1971_upper_bound_of_shortInterval`). |
| [`Erdos381/HoheiselZFR.lean`](./Erdos381/HoheiselZFR.lean) | `5,249` | `0` | Kusmin–Landau + $k$-fold Weyl–van der Corput differencing, Landau–Blaschke–`BorelCaratheodory` decomposition, and `littlewood_zero_free_region`. |
| [`Erdos381/HoheiselZeroDensity.lean`](./Erdos381/HoheiselZeroDensity.lean) | `4,858` | `0` | 4th-order Euler–Maclaurin continuation on $\operatorname{Re}(s) > -3$, zero-avoiding contour cuts, Möbius-mollified $L^2$ bounds, and `carlson_zero_density`. |
| [`Erdos381/Hoheisel.lean`](./Erdos381/Hoheisel.lean) | `3,891` | `0` | Entire cubic B-spline Mellin kernel, `dslope` strip residue extraction, unconditional `hoheisel_short_interval_primes`, and unconditional top-level `[Er44]` + `[Ni71]` + `JSP-000315` + Erdős #381 theorems. |
| [`Audit.lean`](./Audit.lean) | `112` | `0` | Intra-repository elaboration-time `Lean.collectAxioms` audit across `37` core and `Solution` theorems (`[propext, Classical.choice, Quot.sound]` exclusively). |

---

## References

1. **[AE44]** L. Alaoglu and P. Erdős, *On highly composite and similar numbers*, Transactions of the American Mathematical Society **56** (1944), 448–469.
2. **[Be37]** A. Beurling, *Analyse de la loi asymptotique de la distribution des nombres premiers généralisés. I*, Acta Mathematica **68** (1937), 255–291.
3. **[BHLW24]** A. Bouchelaghem, Y. He, Y. Li, and Q. Wu, *On the linear independence measures of logarithms of rational numbers. II*, Journal of the Korean Mathematical Society **61** (2024), no. 2, 293–307 (`https://doi.org/10.4134/JKMS.j230159`).
4. **[Ca20]** F. Carlson, *Über die Nullstellen der Dirichletschen Reihen und der Riemannschen $\zeta$-Funktion*, Arkiv för Matematik, Astronomi och Fysik **15** (1920), No. 20, 1–28.
5. **[Er44]** P. Erdős, *On highly composite numbers*, Journal of the London Mathematical Society **19** (1944), 130–133.
6. **[Ho30]** G. Hoheisel, *Primzahlprobleme in der Analysis*, Sitzungsberichte der Preussischen Akademie der Wissenschaften, Physikalisch-Mathematische Klasse (1930), 580–588 ([zbMATH / JFM `56.0172.02`](https://zbmath.org/56.0172.02)).
7. **[In37]** A. E. Ingham, *On the difference between consecutive primes*, Quarterly Journal of Mathematics **8** (1937), 255–266.
8. **[Li24]** J. E. Littlewood, *On the zeros of the Riemann zeta-function*, Proceedings of the Cambridge Philosophical Society **22** (1924), 295–318.
9. **[Ni71]** J.-L. Nicolas, *Répartition des nombres hautement composés de Ramanujan*, Canadian Journal of Mathematics **23** (1971), 116–130.
10. **[Ni88]** J.-L. Nicolas, *On highly composite numbers*, in *Ramanujan Revisited* (Urbana-Champaign, 1987), Academic Press (1988), 215–244.
11. **[Ra15]** S. Ramanujan, *Highly composite numbers*, Proceedings of the London Mathematical Society (2) **14** (1915), 347–409.
