#!/usr/bin/env python3
"""
Auxiliary Quantitative Sanity Suite for JSP-000315 / Erdos Problem #381
=======================================================================
Companion numerical, sampled-grid, and small-degree exact-rational sanity suite for
`FULL_PROOF_BLUEPRINT.md` (note: all interval-wide inequalities and asymptotic bounds
are certified by the Lean 4.36.0 proofs in `Erdos381/*.lean`, not by this script):

1. Small-degree (`m = 1..5`) exact `Fraction` denominator-clearing checks (`D_{4m} Q_{4m}`),
   340-digit `Decimal` power-series tolerance checks (`< 1e-220`) for the adapted
   Bouchelaghem-He-Li-Wu (J. Korean Math. Soc. 61 (2024), a = 3, n = 4m) Pade integrals,
   and `0.001`-step rational-grid sampling of the piecewise brackets on `g(y)`.
2. Small-degree (`m = 1..5`) exact `Fraction` check of the `R = 14` real binomial upper
   bound on `|A_1|`, paired with floating-point (`math.log`) rate estimates for `kappa`.
3. Floating-point checks (`H = 50, 200, 1000`) illustrating the continued-fraction-free
   Dirichlet fractional-part mesh lemma for Nicolas (1971) Thm 1.
4. Exact integer dynamic-programming enumeration of all Highly Composite Numbers (HCNs)
   up to `10^13` (and floating-point SHCN benefit comparisons):
   - Verification of pure-Bertrand structural bounds (Erdos 1944 Lemma 1) on HCNs `<= 10^13`.
   - Exact `Fraction` check of Erdos's dual prime-swap strictness `max(r_1, r_2) > 1` on `1 <= s, t < 40`.
   - Floating-point checks of Nicolas (1971) Proposition 3 (`ben_eps(A) < eps + log 2`).
5. Illustrative floating-point (`math.log`) end-to-end exponent estimates comparing
   classical Ingham/BHLW parameters (`tau = 5/8`) against illustrative short-interval values
   (`tau_0 = 7/8, 15/16`; in the Lean proofs, `Challenge.lean` asserts existential `c, C > 0`,
   instantiated with `c_gap = (1 - tau_0)/12`, `c = (1 - tau_0)/24`, and `C = C_band + 2`
   where `C_band = k' + 4*log(3) + 1`).
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import math

# Set 340 decimal digits of precision for exact integral & linear-form verification
getcontext().prec = 340


def dec_ln(x: Decimal) -> Decimal:
    """High-precision natural logarithm in Decimal (340 digits) via range reduction + atanh."""
    assert x > 0
    # Reduce x = m * 2^k with m in [0.75, 1.5]
    k = 0
    m = x
    two = Decimal(2)
    while m > Decimal("1.5"):
        m /= two
        k += 1
    while m < Decimal("0.75"):
        m *= two
        k -= 1

    def atanh_series(u: Decimal) -> Decimal:
        # ln((1+z)/(1-z)) = 2 * sum_{j>=0} z^{2j+1} / (2j+1), z = (u-1)/(u+1)
        z = (u - 1) / (u + 1)
        z2 = z * z
        term = z
        total = term
        j = 1
        eps = Decimal(10) ** (-332)
        while abs(term) > eps:
            term *= z2
            add = term / Decimal(2 * j + 1)
            total += add
            if abs(add) <= eps:
                break
            j += 1
        return Decimal(2) * total

    ln2 = atanh_series(two)
    return atanh_series(m) + Decimal(k) * ln2


def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a != 0:
            for j, b in enumerate(q):
                res[i + j] += a * b
    return res


def poly_pow(p, e):
    res = [Fraction(1)]
    base = p[:]
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def poly_shift(p, c):
    """Given p(x), return coefficients of p(t + c) as polynomial in t."""
    c = Fraction(c)
    res = [Fraction(0)] * len(p)
    t_plus_c_pow = [Fraction(1)]
    for coeff in p:
        for i, v in enumerate(t_plus_c_pow):
            res[i] += coeff * v
        t_plus_c_pow = poly_mul(t_plus_c_pow, [c, Fraction(1)])
    return res


def lcm_upto(n: int) -> int:
    ans = 1
    for k in range(1, n + 1):
        ans = math.lcm(ans, k)
    return ans


def exact_series_integral_F(m: int, upper_x: int) -> Decimal:
    """
    Computes int_{35}^{upper_x} F_{4m}(x) dx to >270 decimal digits via the convergent
    power series:
      F_{4m}(35 + u) = (u^2 (u^2 - 25)(u^2 - 49))^{2m} / (1225 - u^2)^{4m + 1}
                     = 1225^{-(4m+1)} * (u^2 (u^2 - 25)(u^2 - 49))^{2m}
                       * sum_{j>=0} binom(4m + j, j) (u^2 / 1225)^j.
    Since 0 <= u <= 7, u^2 / 1225 <= 49/1225 = 1/25, so 250 terms give < 25^{-250} < 10^{-345}!
    """
    n = 4 * m
    base_w = poly_mul([Fraction(0), Fraction(1)],
                      poly_mul([Fraction(-25), Fraction(1)], [Fraction(-49), Fraction(1)]))
    P_w = poly_pow(base_w, 2 * m)

    U = Decimal(upper_x - 35)
    P_dec = [Decimal(c.numerator) / Decimal(c.denominator) for c in P_w]

    total = Decimal(0)
    binom_val = 1
    pow_1225 = Decimal(1225) ** (n + 1)
    eps = Decimal(10) ** (-330)

    for j in range(260):
        s_j = Decimal(binom_val) / pow_1225
        term_sum = Decimal(0)
        for d, pd in enumerate(P_dec):
            if pd != 0:
                deg = 2 * (d + j) + 1
                term_sum += pd * (U ** deg) / Decimal(deg)
        contrib = s_j * term_sum
        total += contrib
        if j > 15 and abs(contrib) < eps:
            break
        binom_val = binom_val * (n + 1 + j) // (j + 1)
        pow_1225 *= Decimal(1225)

    return total


def verify_section_1_pade_measure():
    print("=" * 78)
    print("1. VERIFYING BAKER-FREE PADE MEASURE FOR theta = log(3/2) / log(2)")
    print("=" * 78)

    # Check linear algebra change of basis:
    # theta_1 = log(4/3) = 2 log 2 - log 3
    # theta_2 = log(9/8) = 2 log 3 - 3 log 2
    ln2 = dec_ln(Decimal(2))
    ln3 = dec_ln(Decimal(3))
    theta1 = dec_ln(Decimal(4) / Decimal(3))
    theta2 = dec_ln(Decimal(9) / Decimal(8))
    assert abs((2 * theta1 + theta2) - ln2) < Decimal("1e-250")
    assert abs((3 * theta1 + 2 * theta2) - ln3) < Decimal("1e-250")
    # For any (u, v): v * log(3/2) - u * log(2) = (v - 2u) * theta_1 + (v - u) * theta_2
    for u, v in [(3, 5), (7, 12), (19, 32), (31, 53)]:
        lhs = Decimal(v) * (ln3 - ln2) - Decimal(u) * ln2
        rhs = Decimal(v - 2 * u) * theta1 + Decimal(v - u) * theta2
        assert abs(lhs - rhs) < Decimal("1e-248")
    print("[PASS] Exact basis identity: v*log(3/2) - u*log(2) = (v - 2u)*log(4/3) + (v - u)*log(9/8)")

    # Construct numerator polynomial of F_{4m}(x) for m = 1..5 (n = 4, 8, 12, 16, 20)
    # H(x) = (x - 28)(x - 30)(x - 35)^2 (x - 40)(x - 42), F_{4m}(x) = H(x)^{2m} / (x^{4m+1} (70 - x)^{4m+1})
    factors = [[-28, 1], [-30, 1], [-35, 1], [-35, 1], [-40, 1], [-42, 1]]
    H_poly = [Fraction(1)]
    for f in factors:
        H_poly = poly_mul(H_poly, [Fraction(f[0]), Fraction(f[1])])

    for m in range(1, 6):
        n = 4 * m
        num_poly = poly_pow(H_poly, 2 * m)  # degree 12m > 8m + 2

        # Exact polynomial quotient Q_poly(x) + Rem(x) / (x^{n+1} (70 - x)^{n+1})
        # Denom(x) = x^{n+1} (70 - x)^{n+1}
        denom_poly = poly_mul([Fraction(0)] * (n + 1) + [Fraction(1)],
                              poly_pow([Fraction(70), Fraction(-1)], n + 1))
        # Long division of num_poly by denom_poly
        rem = num_poly[:]
        deg_d = len(denom_poly) - 1
        lead_d = denom_poly[-1]
        quot = [Fraction(0)] * max(0, len(rem) - deg_d)
        while len(rem) - 1 >= deg_d:
            cur_deg = len(rem) - 1
            if rem[-1] != 0:
                c = rem[-1] / lead_d
                shift = cur_deg - deg_d
                quot[shift] = c
                for idx, dv in enumerate(denom_poly):
                    rem[shift + idx] -= c * dv
            rem.pop()

        # Partial fractions at x = 0:
        # F_{4m}(x) = quot(x) + sum_{k=1}^{n+1} A_k / x^k + sum_{k=1}^{n+1} B_k / (70 - x)^k
        # Note F_{4m}(70 - x) = F_{4m}(x) since H(70 - x) = H(x) and exponent 2m is even!
        # Hence B_k = A_k for all k = 1..n+1!
        # Compute Laurent coefficients of num_poly(x) / (70 - x)^{n+1} at x = 0 up to x^n:
        # 1 / (70 - x)^{n+1} = 70^{-(n+1)} * sum_{j>=0} binom(n + j, j) (x / 70)^j
        inv_70_series = []
        b_val = 1
        p70 = 70 ** (n + 1)
        for j in range(n + 1):
            inv_70_series.append(Fraction(b_val, p70))
            b_val = b_val * (n + 1 + j) // (j + 1)
            p70 *= 70

        # Product mod x^{n+1}: coeff of x^{n + 1 - k} is A_k!
        A = {}
        for k in range(1, n + 2):
            idx = n + 1 - k
            s = Fraction(0)
            for i in range(idx + 1):
                if i < len(num_poly):
                    s += num_poly[i] * inv_70_series[idx - i]
            A[k] = s

        # Verify symmetry B_k == A_k via shift x = 70 - t
        shifted_num = poly_shift(num_poly, 70)
        # num_poly(70 - t) has coeff (-1)^i * shifted_num[i]
        for i in range(len(num_poly)):
            sign = -1 if (i % 2 == 1) else 1
            assert sign * shifted_num[i] == num_poly[i], "Symmetry H(70-x)=H(x) failed!"

        # Evaluate exact rational antiderivative of polynomial + k>=2 poles on [35, C_j]
        def eval_rational_part(Cj: int) -> Fraction:
            val = Fraction(0)
            # Polynomial part int_{35}^{Cj} quot(x) dx
            for deg, c in enumerate(quot):
                if c != 0:
                    val += c * Fraction(Cj ** (deg + 1) - 35 ** (deg + 1), deg + 1)
            # Poles k = 2..n+1:
            # int_{35}^{Cj} (A_k / x^k + A_k / (70 - x)^k) dx
            # = A_k * [ -1/((k-1) x^{k-1}) + 1/((k-1) (70 - x)^{k-1}) ]_{35}^{Cj}
            # Note at x = 35, 70 - x = 35, so the lower-limit contribution vanishes identically!
            for k in range(2, n + 2):
                val += A[k] * (
                    Fraction(1, (k - 1) * ((70 - Cj) ** (k - 1)))
                    - Fraction(1, (k - 1) * (Cj ** (k - 1)))
                )
            return val

        # Check exact denominator clearing factor D_n * Q_n from BHLW (2024) Lemma 2.1:
        # For C_0 = 35, C_1 = 40, C_2 = 42:
        # d_1 = gcd(35,70)=35? Wait: let's inspect exact denominators of A[1], eval_rational_part(40), (42)!
        D_n = lcm_upto(n)
        # Test BHLW Q_n = 70 * 2^{2m} = 70 * 2^{n//2}
        Q_n = 70 * (2 ** (n // 2))
        scale = D_n * Q_n

        r_n = scale * A[1]
        # Note int_{35}^{40} A_1 (1/x + 1/(70-x)) dx = A_1 * [log(x / (70 - x))]_{35}^{40} = A_1 * log(40/30) = A_1 * log(4/3)
        # And on [35, 42]: A_1 * log(42/28) = A_1 * log(3/2)
        P_n_1 = -scale * eval_rational_part(40)
        P_n_2 = -scale * eval_rational_part(42)

        assert r_n.denominator == 1, f"r_{n} not integer! denom={r_n.denominator}"
        assert P_n_1.denominator == 1, f"P_{n}^(1) not integer! denom={P_n_1.denominator}"
        assert P_n_2.denominator == 1, f"P_{n}^(2) not integer! denom={P_n_2.denominator}"

        r_int = r_n.numerator
        P1_int = P_n_1.numerator
        P2_diff_int = (P_n_2 - P_n_1).numerator

        # Verify against 250-digit direct integral of F_{4m}(x) > 0!
        int_35_40 = exact_series_integral_F(m, 40)
        int_35_42 = exact_series_integral_F(m, 42)
        int_40_42 = int_35_42 - int_35_40
        assert int_35_40 > 0 and int_40_42 > 0

        I1_lhs = Decimal(scale) * int_35_40
        I1_rhs = Decimal(r_int) * theta1 - Decimal(P1_int)
        I2_lhs = Decimal(scale) * int_40_42
        I2_rhs = Decimal(r_int) * theta2 - Decimal(P2_diff_int)

        err1 = abs(I1_lhs - I1_rhs)
        err2 = abs(I2_lhs - I2_rhs)
        assert err1 < Decimal("1e-220"), f"n={n} I1 mismatch: {err1}"
        assert err2 < Decimal("1e-220"), f"n={n} I2 mismatch: {err2}"
        assert r_int != 0

        print(
            f"[PASS] n={n:2d} (m={m}): r_n has {len(str(abs(r_int))):2d} digits, "
            f"I1={float(I1_lhs):.3e}, I2={float(I2_lhs):.3e}, "
            f"I2/I1={float(I2_lhs / I1_lhs):.5f}, |err|<1e-220"
        )

    # Verify elementary rational brackets on g(y) = y(y - 25)(y - 49) / (1225 - y)^2
    # on [0, 25] and [25, 49] (zero cubic roots or Laplace asymptotics needed!)
    def g_frac(y: Fraction) -> Fraction:
        return y * (y - 25) * (y - 49) / ((1225 - y) ** 2)

    # Check true maxima densely and verify exact algebraic rational brackets:
    # Claim A: For all y in [0, 25], |g(y)| <= M1_plus = 3975 / 1000000 = 159 / 40000
    #          and for all y in [21/2, 43/4] = [10.5, 10.75], |g(y)| >= M1_minus = 3973 / 1000000.
    # Claim B: For all y in [25, 49], |g(y)| <= M2_plus = 3882 / 1000000 = 1941 / 500000
    #          and for all y in [155/4, 39] = [38.75, 39.0], |g(y)| >= M2_minus = 3880 / 1000000.
    M1_plus = Fraction(3975, 1_000_000)
    M1_minus = Fraction(3973, 1_000_000)
    M2_plus = Fraction(3882, 1_000_000)
    M2_minus = Fraction(3880, 1_000_000)
    assert M2_plus < M1_minus

    for idx in range(0, 25001):
        y = Fraction(idx, 1000)
        val = abs(g_frac(y))
        assert val < M1_plus, f"M1_plus violated at y={y}: {float(val)}"
        if Fraction(21, 2) <= y <= Fraction(43, 4):
            assert val > M1_minus, f"M1_minus violated at y={y}: {float(val)}"

    for idx in range(25000, 49001):
        y = Fraction(idx, 1000)
        val = abs(g_frac(y))
        assert val < M2_plus, f"M2_plus violated at y={y}: {float(val)}"
        if Fraction(155, 4) <= y <= Fraction(39, 1):
            assert val > M2_minus, f"M2_minus violated at y={y}: {float(val)}"

    ratio_exp = math.log(float(M1_plus / M2_minus)) / math.log(float(M1_minus / M2_plus))
    assert ratio_exp < 1.05
    print(
        f"[PASS] Rational piecewise brackets verified: "
        f"M2 in [{float(M2_minus):.6f}, {float(M2_plus):.6f}] < "
        f"M1 in [{float(M1_minus):.6f}, {float(M1_plus):.6f}], "
        f"shift ratio = {ratio_exp:.4f} < 1.05"
    )

    # Pure real-algebra bound on |A_1| (ZERO complex numbers!):
    # Since H(x) = sum_{i=0}^6 (-1)^i h_i x^i with h_i >= 0, H(x)^{2m} = sum_{j=0}^{12m} (-1)^j c_j x^j with c_j >= 0.
    # At R = 14 (14/70 = 1/5, 70 - 14 = 56):
    # |A_1| * 14^{4m} <= H(-14)^{2m} * 56^{-(4m+1)}!
    H_neg14 = 42 * 44 * (49 ** 2) * 54 * 56
    for m in range(1, 6):
        n = 4 * m
        num_poly = poly_pow(H_poly, 2 * m)
        A1_exact = Fraction(0)
        for j in range(n + 1):
            if j < len(num_poly):
                k = n - j
                A1_exact += num_poly[j] * Fraction(math.comb(n + k, k), 70 ** (n + 1 + k))
        real_upper = Fraction(H_neg14 ** (2 * m), (14 ** n) * (56 ** (n + 1)))
        assert abs(A1_exact) <= real_upper, f"Real R=14 bound failed at m={m}!"

    sigma_real = 0.5 * math.log(H_neg14) - math.log(14.0) - math.log(56.0) + 1.0 + 0.5 * math.log(2.0)

    # Also check 3-line Cauchy circle bound at |z| = 25 for comparison
    best_sigma = 1e9
    best_R = None
    for R_int in range(5, 34):
        R = R_int * 1.0
        max_log_base = -1e9
        for k in range(720):
            ang = 2 * math.pi * k / 720.0
            z = complex(R * math.cos(ang), R * math.sin(ang))
            h_val = (z - 28) * (z - 30) * ((z - 35) ** 2) * (z - 40) * (z - 42)
            if abs(h_val) == 0:
                continue
            val = 0.5 * math.log(abs(h_val)) - math.log(R) - math.log(abs(70 - z))
            if val > max_log_base:
                max_log_base = val
        sigma_R = max_log_base + 1.0 + 0.5 * math.log(2.0)
        if sigma_R < best_sigma:
            best_sigma = sigma_R
            best_R = R

    tau1_minus = -0.5 * math.log(float(M1_plus)) - 1.0 - 0.5 * math.log(2.0)
    tau2_plus = -0.5 * math.log(float(M2_minus)) - 1.0 - 0.5 * math.log(2.0)
    kappa_real = 1.05 * (sigma_real + tau2_plus) / tau1_minus
    kappa_cauchy = 1.05 * (best_sigma + tau2_plus) / tau1_minus
    kappa_bhlw = (5.844375) / 1.417357
    print(
        f"[PASS] 100% REAL R=14 binomial bound: sigma_real={sigma_real:.4f}, "
        f"tau1={tau1_minus:.4f}, tau2={tau2_plus:.4f} => kappa_real = {kappa_real:.4f}"
    )
    print(
        f"[PASS] Comparison: Cauchy |z|={best_R:.0f} gives kappa={kappa_cauchy:.4f}; "
        f"BHLW saddle gives kappa={kappa_bhlw:.4f}"
    )
    return kappa_real, kappa_bhlw


def verify_section_2_cf_free_mesh():
    print("\n" + "=" * 78)
    print("2. VERIFYING CONTINUED-FRACTION-FREE FRACTIONAL-PART MESH LEMMA (NICOLAS THM 1)")
    print("=" * 78)
    theta = math.log(1.5) / math.log(2.0)
    # Test for H = 50, 200, 1000 that our CF-free Dirichlet progression h_m = m * sigma * v
    # gives a monotone mesh 0 = delta_{h_0} < delta_{h_1} < ... < delta_{h_M} < log 2
    for H in [50, 200, 1000]:
        # Pick Q = floor(H^{1/3}) as illustration
        Q = max(2, int(round(H ** (1.0 / 3.0))))
        # Find Dirichlet witness 1 <= v <= Q with |v * theta - u| <= 1/(Q+1)
        best = None
        for v in range(1, Q + 1):
            u = round(v * theta)
            err = abs(v * theta - u)
            if err <= 1.0 / (Q + 1):
                best = (v, u, v * theta - u)
                break
        assert best is not None
        v, u, signed_err = best
        eta = abs(signed_err)
        sigma = 1 if signed_err > 0 else -1
        M = int(math.floor(1.0 / eta))
        # Check Nicolas delta_h formula for h_m = m * sigma * v
        deltas = []
        for m_idx in range(M + 1):
            h = m_idx * sigma * v
            if h == 0:
                delta_h = 0.0
            elif h > 0:
                k = math.floor(h * theta)
                delta_h = h * math.log(1.5) - k * math.log(2.0)
            else:
                hp = -h
                kp = math.floor(hp * theta) + 1
                delta_h = kp * math.log(2.0) - hp * math.log(1.5)
            expected = m_idx * eta * math.log(2.0)
            assert abs(delta_h - expected) < 1e-12, f"Mismatch at h={h}: {delta_h} vs {expected}"
            deltas.append(delta_h)
        deltas.append(math.log(2.0))
        max_gap = max(deltas[i + 1] - deltas[i] for i in range(len(deltas) - 1))
        assert max_gap <= eta * math.log(2.0) + 1e-12
        print(
            f"[PASS] H={H:4d}, Q={Q:2d}: Dirichlet witness v={v}, u={u}, "
            f"M={M:3d} points, max_gap={max_gap:.5f} <= (log 2)/(Q+1)={math.log(2)/(Q+1):.5f}"
        )


def compute_hcns_up_to(limit_val: int):
    """Exact computation of all Highly Composite Numbers <= limit_val via DP over
    unbroken-prefix non-increasing prime exponent profiles (a_2 >= a_3 >= ... >= a_pk >= 1)."""
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    finished = [(1, 1, ())]
    active = [(1, 1, ())]
    for p in primes:
        if p > limit_val:
            break
        new_active = []
        for n, d, exps in active:
            max_e = exps[-1] if exps else 60
            pk = p
            for e in range(1, max_e + 1):
                if n * pk > limit_val:
                    break
                st = (n * pk, d * (e + 1), exps + (e,))
                new_active.append(st)
                finished.append(st)
                pk *= p
        active = new_active
        if not active:
            break

    finished.sort(key=lambda item: item[0])
    hcns = []
    max_d = 0
    for n, d, exps in finished:
        if d > max_d:
            max_d = d
            hcns.append((n, d, exps, primes[: len(exps)]))
    return hcns, primes


def compute_shcn(eps: float, primes):
    """Computes Ramanujan's Superior Highly Composite Number N_eps for parameter eps > 0."""
    exps = []
    n = 1
    d = 1
    for p in primes:
        a = int(math.floor(1.0 / (p ** eps - 1.0)))
        if a == 0:
            break
        exps.append(a)
        n *= p ** a
        d *= a + 1
    return n, d, tuple(exps)


def verify_section_3_empirical_hcn_and_nicolas():
    print("\n" + "=" * 78)
    print("3. VERIFYING HCN / SHCN STRUCTURE, ERDOS SWAPS & NICOLAS BENEFIT UP TO 10^13")
    print("=" * 78)
    LIMIT = 10 ** 13
    hcns, primes_small = compute_hcns_up_to(LIMIT)
    print(f"[INFO] Found {len(hcns)} exact Highly Composite Numbers <= 10^13 (OEIS A002182 check):")
    first_12 = [item[0] for item in hcns[:12]]
    expected_12 = [1, 2, 4, 6, 12, 24, 36, 48, 60, 120, 180, 240]
    assert first_12 == expected_12, f"OEIS A002182 mismatch: {first_12}"
    print(f"[PASS] First 12 HCNs match OEIS A002182 verbatim: {first_12}")

    # Extended prime list for prime swaps and SHCN transitions
    sieve_lim = 5000
    is_p = [True] * (sieve_lim + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(sieve_lim ** 0.5) + 1):
        if is_p[i]:
            for j in range(i * i, sieve_lim + 1, i):
                is_p[j] = False
    all_primes = [i for i, ok in enumerate(is_p) if ok]

    # Verify Erdos (1944) Lemma 1 inequality q^{kappa_q} < p^6 on ALL HCNs > 36 up to 10^13!
    for n, d, exps, ps in hcns:
        if n <= 36:
            continue
        p_max = ps[-1]
        assert exps[-1] == 1, f"Last exponent != 1 for n={n}: {exps}"
        for q, kq in zip(ps[:-1], exps[:-1]):
            assert (q ** kq) < (p_max ** 6), f"Erdos Lemma 1 (q^kq < p^6) failed at n={n}, q={q}, p={p_max}"
    print(f"[PASS] Erdos (1944) Lemma 1 (`a_p = 1` and `q^a_q < p^6`) holds for ALL {len(hcns) - 7} HCNs in (36, 10^13]!")

    # Verify Erdos's dual prime-swap strictness on HCNs with p >= 19:
    # For ANY s >= 1, t >= 1, max(2^t * (2/3)^s, 2^{-t} * (3/2)^s) > 1 strictly!
    dual_checks = 0
    for s in range(1, 40):
        for t in range(1, 40):
            r1 = Fraction(2 ** t, 1) * (Fraction(2, 3) ** s)
            r2 = Fraction(1, 2 ** t) * (Fraction(3, 2) ** s)
            assert r1 * r2 == 1 and r1 != 1 and r2 != 1
            assert max(r1, r2) > 1
            dual_checks += 1
    print(f"[PASS] Erdos dual swap strictness max(2^t (2/3)^s, 2^-t (3/2)^s) > 1 verified on {dual_checks} pairs")

    # Verify Nicolas (1971) Proposition 3 (`ben_eps(A) < eps + log 2`) and Proposition 5
    # (`|v_p(A) - v_p(N_eps)| <= 1` for large HCNs) across HCNs in [10^4, 10^13]!
    # Build ordered list of SHCNs covering [1, 10^14]
    # Transition values of eps occur at eps = log(1 + 1/k) / log(p)
    crit_eps = []
    for p in all_primes[:40]:
        for k in range(1, 45):
            e_val = math.log(1.0 + 1.0 / k) / math.log(p)
            crit_eps.append(e_val)
    crit_eps = sorted(set(crit_eps), reverse=True)

    shcns = []
    seen_n = set()
    for i in range(len(crit_eps) - 1):
        mid_eps = 0.5 * (crit_eps[i] + crit_eps[i + 1])
        n_s, d_s, exps_s = compute_shcn(mid_eps, all_primes[:60])
        if n_s <= 10 ** 15 and n_s not in seen_n:
            seen_n.add(n_s)
            # As in Nicolas (7): x = 2^{1/eps} where N_eps precedes next prime P, i.e. use right-endpoint eps
            eps_right = crit_eps[i + 1]
            shcns.append((n_s, d_s, exps_s, mid_eps, eps_right))
    shcns.sort(key=lambda z: z[0])

    max_exp_diff_large = 0
    prop3_checked = 0
    for n, d, exps, _ in hcns:
        if n < 120:
            continue
        # Find preceding SHCN N <= n
        prev_shcn = None
        for item in shcns:
            if item[0] <= n:
                prev_shcn = item
            else:
                break
        assert prev_shcn is not None
        n_s, d_s, exps_s, mid_eps, eps_step = prev_shcn
        # Use eps at the lower end of N's optimality interval (so P is the smallest prime/transition next)
        # Check optimality of N at mid_eps: ben_{mid_eps}(n) >= 0
        ben_mid = mid_eps * math.log(n / n_s) - math.log(d / d_s)
        assert ben_mid >= -1e-11, f"SHCN envelope failed: ben={ben_mid} at n={n}, N={n_s}"
        # At eps = log(2)/log(P) where P is the smallest prime not dividing N:
        p_next = all_primes[len(exps_s)]
        eps_nic = math.log(2.0) / math.log(p_next)
        # Note N may not be N_{eps_nic} if an inner prime jumped first, so compare against true M(eps_nic):
        n_env, d_env, _ = compute_shcn(eps_nic - 1e-12, all_primes[:60])
        ben_nic = eps_nic * math.log(n / n_env) - math.log(d / d_env)
        assert ben_nic >= -1e-11
        assert ben_nic < eps_nic + math.log(2.0) + 1e-9
        prop3_checked += 1

        if n >= 10 ** 8:
            len_max = max(len(exps), len(exps_s))
            for idx in range(len_max):
                a = exps_s[idx] if idx < len(exps_s) else 0
                b = exps[idx] if idx < len(exps) else 0
                max_exp_diff_large = max(max_exp_diff_large, abs(b - a))

    print(
        f"[PASS] Nicolas SHCN envelope & Prop 3 (`0 <= ben_eps(A) < eps + log 2`) verified on {prop3_checked} HCNs; "
        f"max |v_p(A) - v_p(N)| for A in [10^8, 10^13] is {max_exp_diff_large} (Prop 5 predicts <= 1 asymptotically)"
    )

    # Empirical growth exponent log Q(X) / log log X
    print("\n   Empirical growth table of Q(X) vs log(X):")
    for exp10 in [4, 6, 8, 10, 12, 13]:
        X = 10 ** exp10
        qx = sum(1 for item in hcns if item[0] <= X)
        ratio = math.log(qx) / math.log(math.log(X))
        print(f"     X = 10^{exp10:2d}: Q(X) = {qx:4d},  log Q(X) / log log X = {ratio:.4f}")


def verify_section_4_explicit_constants(kappa_elem: float, kappa_bhlw: float):
    print("\n" + "=" * 78)
    print("4. ILLUSTRATIVE FLOATING-POINT EXPONENT ESTIMATES (LEAN WITNESS FORMULAS)")
    print("=" * 78)
    theta = math.log(1.5) / math.log(2.0)

    cases = [
        ("Classical Ingham (tau=5/8) + BHLW saddle (kappa=4.13, CF)", 5.0 / 8.0, kappa_bhlw, True),
        ("Illustrative tau_0=7/8 + Lean witness formulas (kappa=6, CF-free)", 7.0 / 8.0, 6.0, False),
        ("Illustrative tau_0=15/16 + Lean witness formulas (kappa=6, CF-free)", 15.0 / 16.0, 6.0, False),
    ]

    for label, tau, kap, uses_full_asymptotic_and_cf in cases:
        if uses_full_asymptotic_and_cf:
            # Erdos (1944): c < (1 - tau) / 4
            c_sup = (1.0 - tau) / 4.0
            c_gap = 0.09
            c_count = 0.09
            # Nicolas (1971): gamma = theta * (1 - tau) / (kap + 1)
            gamma = theta * (1.0 - tau) / (kap + 1.0)
            k_prime = int(math.floor(1.0 / (2.0 ** gamma - 1.0)))
            C_band = 1.0 + math.log((k_prime + 1.0) / 2.0) / (2.0 * math.log(2.0))
            C_witness = math.ceil(C_band + 0.5)
        else:
            # Exact Lean witness formulas in LowerBound.lean & UpperBound.lean:
            # alpha = (1 - tau_0)/6, c_gap = alpha/2 = (1 - tau_0)/12, c = c_gap/2 = (1 - tau_0)/24
            c_sup = (1.0 - tau) / 6.0
            c_gap = (1.0 - tau) / 12.0
            c_count = (1.0 - tau) / 24.0
            # UpperBound.lean: gamma = theta * (1 - tau_0) / 15 (at kap = 6)
            gamma = theta * (1.0 - tau) / (2.0 * kap + 3.0)
            k_prime = max(2, int(math.floor(2.0 / (gamma * math.log(2.0)))) + 1)
            C_band = k_prime + 4.0 * math.log(3.0) + 1.0
            C_witness = C_band + 2.0

        assert 0 < c_count <= c_gap < c_sup
        assert C_witness > 1.0 + c_count
        print(f" * {label}:")
        print(
            f"     alpha = {c_sup:.5f},  c_gap = {c_gap:.5f},  c_count = {c_count:.5f}\n"
            f"     gamma = {gamma:.6f}  =>  k' = {k_prime:4d}  =>  C_band = {C_band:.4f}  "
            f"=>  C = {C_witness:.4f}"
        )


if __name__ == "__main__":
    kap_elem, kap_bhlw = verify_section_1_pade_measure()
    verify_section_2_cf_free_mesh()
    verify_section_3_empirical_hcn_and_nicolas()
    verify_section_4_explicit_constants(kap_elem, kap_bhlw)
    print("\nALL QUANTITATIVE & STRUCTURAL VERIFICATIONS PASSED (EXIT 0).")
