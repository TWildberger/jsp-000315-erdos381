# JSP-000315 / Erdős Problem #381 — Primary-Source Audit & Lean 4.36.0 Summary Blueprint

**Co-Authors:** Tyler Wildberger and Anugya Sood (Hebrew University of Jerusalem; ISF MAPATZ Grant No. 399/23)

## 1. Specification & Primary Sources Audited
- **P. Erdős (1944)** — *On highly composite numbers*, *J. London Math. Soc.* **19** (1944), 130–133 (`https://doi.org/10.1112/jlms/19.75_Part_3.130`).
- **J.-L. Nicolas (1971 & 1988)** — *Répartition des nombres hautement composés de Ramanujan*, *Canad. J. Math.* **23** (1971), 116–130 (`https://doi.org/10.4153/CJM-1971-012-1`), and *On highly composite numbers*, in *Ramanujan Revisited* (1988), 215–244.
- **A. Bouchelaghem, Y. He, Y. Li, and Q. Wu (2024)** — *On the linear independence measures of logarithms of rational numbers. II*, *J. Korean Math. Soc.* **61** (2024), no. 2, 293–307 (`https://doi.org/10.4134/JKMS.j230159`).
- **G. Hoheisel (1930)** — *Primzahlprobleme in der Analysis*, *Sitzungsber. Preuss. Akad. Wiss., Phys.-Math. Kl.* (1930), 580–588 (`https://zbmath.org/56.0172.02`).
- **Problem Statement (`erdosproblems.com/381` & `JSP-000315`, formalized existentially in [`Challenge.lean`](./Challenge.lean)):**
  - `IsHighlyComposite n`: $1 \le n \land \forall m \in [1, n),\ \tau(m) < \tau(n)$ (`σ 0 m < σ 0 n`).
  - `Q(x)`: number of highly composite integers $n \in [1, x]$.
  - **Existential Two-Sided Power-of-$\log x$ Growth (`JSP-000315`):**
    $$\exists c > 0,\ \exists C > 0,\ 1 + c \le C \;\land\; \forall^\infty x,\quad (\log x)^{1 + c} \le Q(x) \le (\log x)^C,$$
    which simultaneously gives the **negative resolution of Erdős #381** under both equivalent universally quantified formulations (`erdos_381_neg`: $\neg \forall k \ge 1,\ \exists c_k > 0,\ \forall^\infty x,\ c_k(\log x)^k \le Q(x)$, and `erdos_381_neg_monic`: $\neg \forall k \ge 1,\ \forall^\infty x,\ (\log x)^k \le Q(x)$).

## 2. Structural Proof Audit Summary (See [`blueprint/FULL_PROOF_BLUEPRINT.md`](./blueprint/FULL_PROOF_BLUEPRINT.md))
1. **Strictness nuance on Erdős (1944, p. 131):**
   In Erdős's two dual prime-swap perturbations $m_1$ and $m_2$ with $s, t \ge 1$, the divisor ratios satisfy $\frac{d(m_1)}{d(n)} \ge 2^t (2/3)^s$ and $\frac{d(m_2)}{d(n)} = 2^{-t} (3/2)^s$. Their product is $\ge 1$, and neither bound can equal $1$ because $2^{t+s} \ne 3^s$ for $s \ge 1$ ($3 \nmid 2^{t+s}$). Thus strictly $\max(d(m_1), d(m_2)) > d(n)$, forcing a new highly composite record $n_1 \in (n, m_i]$.
2. **Why Hoheisel (1930) Is Required (Beurling Barrier) & Audited Lean Lower-Bound Witnesses:**
   - Although Lemmas 1–3 of Erdős (1944, pp. 132–133) use only Bertrand's postulate, Chebyshev bounds, and `WeakPNT`, dyadic Chebyshev + pigeonhole alone *cannot* prove $Q(x) \ge (\log x)^{1+c}$ because the exponent-transition scales $x_k = x^{\log_2(1 + 1/k)}$ are multiplicatively coupled (an explicit Beurling generalized-prime counterexample is given in [`blueprint/FULL_PROOF_BLUEPRINT.md`](./blueprint/FULL_PROOF_BLUEPRINT.md) §3.1).
   - `Erdos381/HoheiselZFR.lean`, `Erdos381/HoheiselZeroDensity.lean`, and `Erdos381/Hoheisel.lean` formalize Hoheisel's (1930) short-interval prime existence theorem unconditionally with $\tau_0 = 1 - \min\!\bigl(\tfrac{1}{16},\, \frac{c_{\mathrm{ZFR}}}{12(A_{\mathrm{Carl}} + 6)}\bigr) \in [\tfrac{15}{16}, 1)$, and `Erdos381/LowerBound.lean` instantiates the existential gap exponent with $c_{\mathrm{gap}} = (1 - \tau_0)/12$ and the existential counting lower-bound exponent with $c = (1 - \tau_0)/24$.
3. **Nicolas (1971) Upper Bound $Q(x) \le (\log x)^C$ & Adapted Bouchelaghem–He–Li–Wu (2024) Padé Measure:**
   `Erdos381/Log2Log3Measure.lean` adapts Bouchelaghem, He, Li, and Wu (2024) ($n = 4m$, real binomial residue bound at $R = 14$, piecewise rational shift $m' = \lceil \tfrac{21}{20} m \rceil$) to prove $|v \log_2(3/2) - u| \ge c_1 v^{-6}$, and `Erdos381/UpperBound.lean` combines finite zero-benefit tie-toggling with a continued-fraction-free Dirichlet benefit mesh ($\gamma = \theta(1 - \tau_0)/15$) to instantiate the existential upper-bound exponent with $C = C_{\mathrm{band}} + 2$, where $C_{\mathrm{band}} = k' + 4 \log 3 + 1$ and $k' = \max(2, \lfloor 2 / (\gamma \log 2)\rfloor + 1)$.
