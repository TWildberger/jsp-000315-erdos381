# JSP-000315 / Erdős Problem #381 — Primary-Source Audit & Lean 4.36.0 Blueprint

**Co-Authors:** Tyler Wildberger and Anugya Sood (Hebrew University of Jerusalem; ISF MAPATZ Grant No. 399/23)

## 1. Specification & Primary Sources Downloaded Locally (`references/`)
- **`Erdos_1944_On_Highly_Composite_Numbers_JLMS.pdf`** — P. Erdős, *On highly composite numbers*, J. London Math. Soc. **19** (1944), 130–133.
- **`Nicolas_1969_1971_Repartition_HCN_Bordeaux.pdf`** & **`Nicolas_1988_On_Highly_Composite_Numbers_Survey.pdf`** — J.-L. Nicolas, *Répartition des nombres hautement composés de Ramanujan*, Canad. J. Math. **23** (1971), 116–130 & 1988 Ramanujan Centenary survey.
- **Problem Statement (`erdosproblems.com/381` & `JSP-000315`):**
  - `IsHighlyComposite n`: $1 \le n \land \forall m \in [1, n),\ \tau(m) < \tau(n)$ (`σ 0 m < σ 0 n`).
  - `Q(x)`: number of highly composite integers $n \in [1, x]$.
  - **Two-Sided Polynomial-in-$\log x$ Growth (`JSP-000315`):**
    $$\exists c > 0,\ \exists C > 0,\ \forall^\infty x,\quad (\log x)^{1 + c} \le Q(x) \le (\log x)^C,$$
    which simultaneously gives the **negative resolution of Erdős #381** ($\neg \forall k \ge 1,\ Q(x) \gg_k (\log x)^k$).

## 2. Structural Proof Audit (Pre-Notes Findings)
1. **Strictness nuance on Erdős (1944, p. 131):**
   In Erdős's two dual prime-swap perturbations $n_1 = n V / u$ and $n_2 = n U / v$ with $s, t \ge 1$, the divisor ratios satisfy
   $$\frac{d(n_1)}{d(n)} \ge 2^t \left(\frac{2}{3}\right)^s, \qquad \frac{d(n_2)}{d(n)} = 2^{-t} \left(\frac{3}{2}\right)^s.$$
   Their product is $\ge 1$, and neither bound can equal $1$ because $2^{t+s} \ne 3^s$ for $s \ge 1$ ($3 \nmid 2^{t+s}$). Thus **strictly** $\max(d(n_1), d(n_2)) > d(n)$, which immediately forces a *new* highly composite record $n' = \min\{k \ge 1 : d(k) \ge d(n_i)\} \in (n, n_i]$ without needing any tie-breaking assumption.
2. **Stock-Mathlib Prime Bounds vs. Hoheisel/Ingham:**
   - Erdős's 1944 *pointwise* gap theorem ($n' < n + n(\log n)^{-c}$ for *every* highly composite $n$) cites Hoheisel/Ingham short-interval prime asymptotics on $(x, x + x^{5/8})$.
   - However, for the **counting-function lower bound** $Q(x) \ge (\log x)^{1+c}$ (the actual statement of Erdős #381 / `JSP-000315`), Chebyshev prime density (`Mathlib.NumberTheory.Chebyshev`) + pigeonhole / Dirichlet approximation over short subintervals of dyadic prime windows supplies dense prime clusters around $p$ and $q$ without any zeta-zero-density machinery.
   - Meanwhile, Lemmas 1–3 of Erdős (1944, pp. 132–133) ($q^{\kappa_q} < p^6$, $c_1 \log n < p < c_2 \log n$, $\kappa_q = 1$ on $(\frac{1}{2}p, p]$, $\kappa_q = 2$ on $(2\sqrt{p}, 4\sqrt{p})$) use only **Bertrand's postulate** (`Mathlib.NumberTheory.Bertrand`) and Chebyshev's bounds!
3. **Nicolas (1971) Upper Bound $Q(x) \le (\log x)^C$:**
   Uses Ramanujan's superior highly composite envelope ($\max_{n \ge 1} d(n)/n^\varepsilon$) and Nicolas's benefit function $b_\varepsilon(n) = \varepsilon \log n - \log d(n) + \max_m (\log d(m) - \varepsilon \log m)$ to bound the number of exponent deviations from the nearest superior highly composite profile, yielding $Q(x) \ll (\log x)^C$.
