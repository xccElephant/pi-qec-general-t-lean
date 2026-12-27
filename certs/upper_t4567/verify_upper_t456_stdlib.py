#!/usr/bin/env python3
"""
ZERO-SHARED-CODE, 100% PURE-PYTHON-STDLIB, ZERO-FLOAT INDEPENDENT VERIFIER
for exact rational Banach/Krawczyk existence proofs of permutation-invariant
quantum codes at n = 3t^2 + 3t + 1 (t = 4, 5, 6, 7).

Imports ONLY Python standard library modules:
  fractions, gzip, json, math, pathlib, sys, time.
Contains ZERO numpy, ZERO scipy, ZERO mpmath, and ZERO floating-point
arithmetic in any mathematical proof step.

For each certificate `exact_rational_cert_n{n}_t{t}.json.gz`, verifies:
  1. Structural validity and exact orthonormality of the PR ansatz:
     - |0_L> supported strictly on even Dicke weights, |1_L> strictly on odd
       Dicke weights (disjoint => <0_L|1_L> == 0 identically).
     - C(n, n - 2k) == C(n, 2k) => <1_L|1_L> == <0_L|0_L> identically.
     - Equation 0 (unscaled, eq_shifts[0] == 0) is identically
       2*(<0_L|0_L> - 1) == 0, AND exact interval enclosure of <0_L|0_L>
       over B_inf(z0, r) is strictly positive (0 not in box).
  2. Independent exact Q-span proof over ALL C(2t+3, 3) Pauli weight classes
     (wx, wy, wz) with wx + wy + wz <= 2t:
     - Computes <D^n_u | X^{wx} Y^{wy} Z^{wz} I^{n-w} | D^n_v> directly from
       computational-basis Pauli definitions (X|b>=|1-b>, Y|b>=i(-1)^b|1-b>,
       Z|b>=(-1)^b|b>).
     - Verifies via exact sparse Gaussian elimination over Q (fractions.Fraction)
       that all m - 1 = 3t(t+1)/2 PR homogeneous equations are linearly
       independent AND that BOTH <0_L|P|0_L> - <1_L|P|1_L> and <0_L|P|1_L>
       for EVERY weight <= 2t Pauli class lie strictly in their Q-span.
  3. Independent exact rational quadratic Banach contraction theorem AND
     exact rational Krawczyk interval-Newton theorem in fractions.Fraction:
     - delta = ||I - C J(z0)||_inf < 1   (proves C, J(z0) invertible)
     - eta + delta * r + K2 * r^2 < r    (Banach self-map into int B_inf(z0, r))
     - kappa = delta + 2 * K2 * r < 1    (Banach strict contraction)
     - ||I - C F'(X)||_inf < 1           (Krawczyk contraction)
     - max_i |K(X)_i - z0_i| < r         (Krawczyk K(X) subset int(X))
"""
import gzip
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path


def fmt_frac_sci(f: Fraction, sig: int = 6) -> str:
    """Format a non-negative exact Fraction in scientific notation using int arithmetic ONLY."""
    assert f >= 0
    if f == 0:
        return "0"
    num = f.numerator
    den = f.denominator
    # Find integer exponent e such that 10^e <= num/den < 10^(e+1)
    # Approximate e from bit lengths, then adjust exactly with integer comparisons.
    e = ((num.bit_length() - den.bit_length()) * 30103) // 100000
    while True:
        if e >= 0:
            lhs = num
            rhs = den * (10 ** e)
        else:
            lhs = num * (10 ** (-e))
            rhs = den
        if lhs < rhs:
            e -= 1
        elif lhs >= rhs * 10:
            e += 1
        else:
            break
    # Now 1 <= (num/den) * 10^(-e) < 10. Compute rounded integer with `sig` digits.
    scale = (sig - 1) - e
    if scale >= 0:
        scaled_num = num * (10 ** scale)
        scaled_den = den
    else:
        scaled_num = num
        scaled_den = den * (10 ** (-scale))
    # Round half up using pure integer arithmetic
    q, rem = divmod(scaled_num, scaled_den)
    if 2 * rem >= scaled_den:
        q += 1
    if q == 10 ** sig:
        q //= 10
        e += 1
    digits = str(q).rjust(sig, "0")
    sign_e = "+" if e >= 0 else "-"
    return f"{digits[0]}.{digits[1:]}e{sign_e}{abs(e):02d}"


def comb_exact(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def pauli_dicke_matrix_num(n: int, wx: int, wy: int, wz: int, u: int, v: int) -> int:
    """
    Exact integer numerator N such that:
      <D^n_u | X^{wx} Y^{wy} Z^{wz} I^{n-wx-wy-wz} | D^n_v>
        = i^{wy} * N / sqrt(C(n, u) * C(n, v)).

    Derived directly from computational basis definitions:
      |D^n_v> = C(n, v)^{-1/2} sum_{|x|=v} |x>,
      X|b> = |1-b>, Y|b> = i*(-1)^b |1-b>, Z|b> = (-1)^b |b>.
    """
    w = wx + wy + wz
    wi = n - w
    diff = wx + wy + v - u
    if diff % 2 != 0:
        return 0
    s = diff // 2  # kx + ky = s
    if s < 0 or s > wx + wy:
        return 0
    rem = v - s    # kz + ki = v - s
    if rem < 0 or rem > wz + wi:
        return 0

    # sum_{kx + ky = s} C(wx, kx) C(wy, ky) (-1)^ky
    sum_xy = 0
    kx_lo = max(0, s - wy)
    kx_hi = min(wx, s)
    for kx in range(kx_lo, kx_hi + 1):
        ky = s - kx
        term = math.comb(wx, kx) * math.comb(wy, ky)
        if ky & 1:
            sum_xy -= term
        else:
            sum_xy += term
    if sum_xy == 0:
        return 0

    # sum_{kz + ki = rem} C(wz, kz) C(wi, ki) (-1)^kz
    sum_zi = 0
    kz_lo = max(0, rem - wi)
    kz_hi = min(wz, rem)
    for kz in range(kz_lo, kz_hi + 1):
        ki = rem - kz
        term = math.comb(wz, kz) * math.comb(wi, ki)
        if kz & 1:
            sum_zi -= term
        else:
            sum_zi += term

    return sum_xy * sum_zi


def build_independent_pr_equations(n: int, t: int):
    """
    Independently construct the m = 1 + 3*t*(t+1)//2 exact integer quadratic forms
    Q2_i (symmetric, stored as sparse dict {(a, b): int}) and rhs2_i for the
    Pollatsek-Ruskai odd-n ansatz:
      |0_L> = sum_{k=0}^{m-1} y_k sqrt(C(n, 2k)) |D^n_{2k}>
      |1_L> = sum_{k=0}^{m-1} y_k sqrt(C(n, n-2k)) |D^n_{n-2k}>.
    """
    assert n % 2 == 1
    m = (n + 1) // 2
    d_err = 2 * t
    eqs = []

    # Equation 0: Normalization 2 * (<0_L|0_L> - 1) = 0
    d_norm = {(k, k): 2 * math.comb(n, 2 * k) for k in range(m)}
    eqs.append(("norm", d_norm, 2))

    # C3 equations: 0 <= a <= b <= 2t, (b-a) even, a + b < 2t
    for a in range(d_err + 1):
        for b in range(a, d_err + 1):
            if (b - a) % 2 == 0 and a + b < d_err:
                mat = {}
                sh = (b - a) // 2
                for k in range(m):
                    k2 = k + sh
                    if 0 <= k2 < m:
                        c = comb_exact(n - d_err, 2 * k - a) - comb_exact(n - d_err, 2 * k - (d_err - b))
                        if c != 0:
                            mat[(k, k2)] = mat.get((k, k2), 0) + c
                            mat[(k2, k)] = mat.get((k2, k), 0) + c
                mat = {key: val for key, val in mat.items() if val != 0}
                eqs.append((f"C3_{a}_{b}", mat, 0))

    # C2 equations: 0 <= a, b <= 2t, (b-a) odd, (a, b) <= (2t-b, 2t-a)
    for a in range(d_err + 1):
        for b in range(d_err + 1):
            if (b - a) % 2 == 1 and (a, b) <= (d_err - b, d_err - a):
                mat = {}
                for k in range(m):
                    j2 = 2 * k - a + b
                    k2 = (n - j2) // 2
                    if 0 <= k2 < m:
                        c = comb_exact(n - d_err, 2 * k - a)
                        if c != 0:
                            mat[(k, k2)] = mat.get((k, k2), 0) + c
                            mat[(k2, k)] = mat.get((k2, k), 0) + c
                mat = {key: val for key, val in mat.items() if val != 0}
                eqs.append((f"C2_{a}_{b}", mat, 0))

    assert len(eqs) == m
    return eqs


def verify_exact_pauli_q_span(n: int, t: int, eqs):
    """
    Exact Q-span proof over ALL C(2t+3, 3) Pauli weight classes (wx, wy, wz)
    with wx + wy + wz <= 2t, using sparse exact Gaussian elimination over Q
    (fractions.Fraction).
    """
    m = (n + 1) // 2
    d_err = 2 * t

    # Extract upper-triangular sparse Fraction vectors for the m - 1 homogeneous PR equations
    def to_upper_sparse(mat_dict):
        row = {}
        for (i, j), v in mat_dict.items():
            if i <= j and v != 0:
                row[(i, j)] = Fraction(v)
        return row

    # Build exact row-echelon basis over Q (each entry: (pivot_key, normalized_sparse_row))
    basis = []
    for lbl, mat_dict, rhs2 in eqs[1:]:
        assert rhs2 == 0
        # Verify symmetry of every PR matrix
        for (i, j), v in mat_dict.items():
            assert mat_dict.get((j, i), 0) == v, f"Asymmetric PR form {lbl}"
        row = to_upper_sparse(mat_dict)
        for pkey, brow in basis:
            fac = row.get(pkey)
            if fac is not None:
                for col, bval in brow.items():
                    nv = row.get(col, Fraction(0)) - fac * bval
                    if nv == 0:
                        row.pop(col, None)
                    else:
                        row[col] = nv
        assert len(row) > 0, f"PR form {lbl} is linearly dependent!"
        pkey = min(row.keys())
        inv = Fraction(1) / row[pkey]
        norm_row = {col: val * inv for col, val in row.items()}
        basis.append((pkey, norm_row))

    assert len(basis) == m - 1, f"Expected rank {m-1}, got {len(basis)}"

    def in_q_span(upper_int_dict) -> bool:
        if not upper_int_dict:
            return True
        row = {col: Fraction(val) for col, val in upper_int_dict.items() if val != 0}
        for pkey, brow in basis:
            fac = row.get(pkey)
            if fac is not None:
                for col, bval in brow.items():
                    nv = row.get(col, Fraction(0)) - fac * bval
                    if nv == 0:
                        row.pop(col, None)
                    else:
                        row[col] = nv
        return len(row) == 0

    # Check EVERY SINGLE Pauli weight class (wx, wy, wz) with wx + wy + wz <= 2t!
    n_classes = 0
    for wx in range(d_err + 1):
        for wy in range(d_err + 1 - wx):
            wxy = wx + wy
            for wz in range(d_err + 1 - wxy):
                n_classes += 1
                diag_upper = {}
                off_upper = {}

                # Notice: <D^n_u | P | D^n_v> = 0 unless |u - v| <= wx + wy and (u - v) == wxy (mod 2).
                # Still call pauli_dicke_matrix_num directly over all valid index pairs!
                for k1 in range(m):
                    u0 = 2 * k1
                    u1 = n - 2 * k1

                    # Diagonal difference: <c0|P|c0> - <c1|P|c1>
                    # Nonzero only when |2*k1 - 2*k2| <= wxy
                    k2_lo = max(0, k1 - wxy // 2)
                    k2_hi = min(m - 1, k1 + wxy // 2)
                    for k2 in range(k2_lo, k2_hi + 1):
                        v0 = 2 * k2
                        v1 = n - 2 * k2
                        c00 = pauli_dicke_matrix_num(n, wx, wy, wz, u0, v0)
                        c11 = pauli_dicke_matrix_num(n, wx, wy, wz, u1, v1)
                        diff = c00 - c11
                        if diff != 0:
                            a, b = (k1, k2) if k1 <= k2 else (k2, k1)
                            diag_upper[(a, b)] = diag_upper.get((a, b), 0) + diff

                    # Off-diagonal: <c0|P|c1>
                    # u0 = 2*k1, v1 = n - 2*k2 => |2*(k1+k2) - n| <= wxy
                    k2_off_lo = max(0, (n - wxy - 2 * k1 + 1) // 2)
                    k2_off_hi = min(m - 1, (n + wxy - 2 * k1) // 2)
                    for k2 in range(k2_off_lo, k2_off_hi + 1):
                        v1 = n - 2 * k2
                        c01 = pauli_dicke_matrix_num(n, wx, wy, wz, u0, v1)
                        if c01 != 0:
                            a, b = (k1, k2) if k1 <= k2 else (k2, k1)
                            off_upper[(a, b)] = off_upper.get((a, b), 0) + c01

                # Note: symmetrized Q2 has diagonal entries 2*diag_upper[(k,k)] and
                # off-diagonal entries diag_upper[(a,b)] (since both (a,b) and (b,a) were added).
                # Double diagonal entries so the matrix matches B + B^T identically!
                for k in range(m):
                    if (k, k) in diag_upper:
                        diag_upper[(k, k)] *= 2
                    if (k, k) in off_upper:
                        off_upper[(k, k)] *= 2

                # Strip any exact zeros after cancellation
                diag_upper = {col: val for col, val in diag_upper.items() if val != 0}
                off_upper = {col: val for col, val in off_upper.items() if val != 0}

                assert in_q_span(diag_upper), (
                    f"Q-span check FAILED for <0_L|P|0_L>-<1_L|P|1_L> at {(wx, wy, wz)}"
                )
                assert in_q_span(off_upper), (
                    f"Q-span check FAILED for <0_L|P|1_L> at {(wx, wy, wz)}"
                )

    expected_classes = math.comb(d_err + 3, 3)
    assert n_classes == expected_classes
    return n_classes, len(basis)


def verify_certificate(cert_path: Path):
    t_total_0 = time.perf_counter()
    gz_bytes = cert_path.stat().st_size
    with gzip.open(cert_path, "rb") as fh:
        raw_bytes = fh.read()
    cert = json.loads(raw_bytes.decode("utf-8"))

    n = cert["n"]
    t = cert["t"]
    m = cert["m"]
    p_shifts = cert["p_shifts"]
    eq_shifts = cert["eq_shifts"]
    z0_bits = cert["z0_bits"]
    z0_ints = cert["z0_ints"]
    C_bits = cert["C_bits"]
    C_ints = cert["C_ints"]
    r_num = cert["r_num"]
    r_den = cert["r_den"]

    # --- STEP 1: Structural & Orthonormality Verification ---
    assert isinstance(n, int) and isinstance(t, int) and isinstance(m, int)
    assert t >= 1
    assert n % 2 == 1
    assert n == 3 * t * t + 3 * t + 1
    assert m == (n + 1) // 2
    assert len(p_shifts) == m and all(isinstance(s, int) for s in p_shifts)
    assert len(eq_shifts) == m and all(isinstance(s, int) for s in eq_shifts)
    assert eq_shifts[0] == 0, "Normalization equation must remain unscaled (eq_shifts[0] == 0)"
    assert len(z0_ints) == m and all(isinstance(v, int) for v in z0_ints)
    assert len(C_ints) == m and all(len(row) == m and all(isinstance(v, int) for v in row) for row in C_ints)
    assert isinstance(z0_bits, int) and z0_bits >= 0
    assert isinstance(C_bits, int) and C_bits >= 0
    assert isinstance(r_num, int) and isinstance(r_den, int) and r_num > 0 and r_den > 0

    # Strict orthogonality & equal-norm verification on Dicke supports:
    even_support = {2 * k for k in range(m)}
    odd_support = {n - 2 * k for k in range(m)}
    assert even_support.isdisjoint(odd_support), "Dicke supports of |0_L> and |1_L> not disjoint!"
    assert even_support | odd_support == set(range(n + 1))
    for k in range(m):
        assert math.comb(n, n - 2 * k) == math.comb(n, 2 * k)

    # Independently build the exact PR equations
    eqs = build_independent_pr_equations(n, t)
    assert eqs[0][0] == "norm" and eqs[0][2] == 2
    for k in range(m):
        assert eqs[0][1][(k, k)] == 2 * math.comb(n, 2 * k)

    # --- STEP 2: Independent Exact Q-Span Proof across ALL weight <= 2t Pauli classes ---
    t_span_0 = time.perf_counter()
    n_pauli_classes, pr_rank = verify_exact_pauli_q_span(n, t, eqs)
    dt_span = time.perf_counter() - t_span_0

    # --- STEP 3: Independent Zero-Float Exact Rational Banach & Krawczyk Proof ---
    t_bk_0 = time.perf_counter()

    z0 = [Fraction(v, 1 << z0_bits) for v in z0_ints]
    C = [[Fraction(C_ints[i][j], 1 << C_bits) for j in range(m)] for i in range(m)]
    r = Fraction(r_num, r_den)

    # Build sparse exact rational A_exact[i] and verify exact symmetry
    A_sparse = []
    by_ab = {}
    rhs_exact = []
    for i, (lbl, mat_dict, rhs2) in enumerate(eqs):
        es = eq_shifts[i]
        entries = []
        for (a, b), v in mat_dict.items():
            assert mat_dict.get((b, a), 0) == v, f"Asymmetric matrix {lbl}"
            sh = es - p_shifts[a] - p_shifts[b]
            if sh >= 0:
                val = Fraction(v << sh, 1)
            else:
                val = Fraction(v, 1 << (-sh))
            entries.append((a, b, val))
            by_ab.setdefault((a, b), []).append((i, val))
        A_sparse.append(entries)
        rhs_exact.append(Fraction(rhs2 << es, 1) if es >= 0 else Fraction(rhs2, 1 << (-es)))

    # Strict interval enclosure of <0_L|0_L> = (1/2) * sum_k A_0[k,k] z_k^2 on B_inf(z0, r)
    norm_lo = Fraction(0)
    norm_hi = Fraction(0)
    for k in range(m):
        c_k = Fraction(math.comb(n, 2 * k), 1 << (2 * p_shifts[k]))
        lo_k = z0[k] - r
        hi_k = z0[k] + r
        if lo_k <= 0 <= hi_k:
            sq_lo = Fraction(0)
            sq_hi = max(lo_k * lo_k, hi_k * hi_k)
        else:
            sq_lo = min(lo_k * lo_k, hi_k * hi_k)
            sq_hi = max(lo_k * lo_k, hi_k * hi_k)
        norm_lo += c_k * sq_lo
        norm_hi += c_k * sq_hi
    assert norm_lo > 0, "Norm enclosure touches zero!"
    assert norm_lo < Fraction(1) < norm_hi or (norm_lo <= Fraction(1) <= norm_hi), (
        "1 not inside norm enclosure of box!"
    )

    # Exact F(z0) and J(z0)
    F0 = [Fraction(0)] * m
    J0 = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        Az = [Fraction(0)] * m
        for a, b, val in A_sparse[i]:
            Az[a] += val * z0[b]
        f_val = -rhs_exact[i]
        for a in range(m):
            if Az[a] != 0:
                f_val += z0[a] * Az[a]
                J0[i][a] = 2 * Az[a]
        F0[i] = f_val

    # CF0 = C * F(z0), eta = ||CF0||_inf
    CF0 = [sum(C[i][j] * F0[j] for j in range(m)) for i in range(m)]
    eta = max(abs(v) for v in CF0)

    # E = I - C * J(z0), delta = ||E||_inf
    E = [
        [(Fraction(1) if i == k else Fraction(0)) - sum(C[i][j] * J0[j][k] for j in range(m))
         for k in range(m)]
        for i in range(m)
    ]
    delta = max(sum(abs(E[i][k]) for k in range(m)) for i in range(m))

    # Group nonzero (a, b) by row a for exact sparse evaluation of M_i[a, b] = sum_j C[i][j] A_j[a, b]
    by_a = [[] for _ in range(m)]
    for (a, b), jvals in by_ab.items():
        by_a[a].append((b, jvals))

    K2 = Fraction(0)
    krawczyk_inf = Fraction(0)
    krawczyk_rad_max = Fraction(0)

    for i in range(m):
        Ci = C[i]
        Ei = E[i]
        m_i_sum = Fraction(0)
        row_l1_kraw = Fraction(0)
        for a in range(m):
            row_a_sum = Fraction(0)
            for b, jvals in by_a[a]:
                v = Fraction(0)
                for j, aval in jvals:
                    v += Ci[j] * aval
                if v < 0:
                    row_a_sum -= v
                else:
                    row_a_sum += v
            m_i_sum += row_a_sum
            ea = -Ei[a] if Ei[a] < 0 else Ei[a]
            row_l1_kraw += ea + 2 * r * row_a_sum
        if m_i_sum > K2:
            K2 = m_i_sum
        if row_l1_kraw > krawczyk_inf:
            krawczyk_inf = row_l1_kraw
        cf_abs = -CF0[i] if CF0[i] < 0 else CF0[i]
        rad_i = cf_abs + row_l1_kraw * r
        if rad_i > krawczyk_rad_max:
            krawczyk_rad_max = rad_i

    self_map_lhs = eta + delta * r + K2 * r * r
    kappa = delta + 2 * K2 * r

    # ALL FIVE STRICT EXACT RATIONAL INEQUALITIES:
    assert delta < Fraction(1), f"FAILED delta < 1: {fmt_frac_sci(delta)}"
    assert self_map_lhs < r, f"FAILED Banach self-map: {fmt_frac_sci(self_map_lhs)} >= {fmt_frac_sci(r)}"
    assert kappa < Fraction(1), f"FAILED Banach contraction: {fmt_frac_sci(kappa)}"
    assert krawczyk_inf < Fraction(1), f"FAILED Krawczyk ||I - C F'(X)||_inf < 1: {fmt_frac_sci(krawczyk_inf)}"
    assert krawczyk_rad_max < r, f"FAILED Krawczyk K(X) subset int(X): {fmt_frac_sci(krawczyk_rad_max)} >= {fmt_frac_sci(r)}"

    dt_bk = time.perf_counter() - t_bk_0
    dt_total = time.perf_counter() - t_total_0

    result = {
        "t": t,
        "n": n,
        "m": m,
        "cert_file": str(cert_path),
        "cert_gzip_bytes": gz_bytes,
        "cert_raw_bytes": len(raw_bytes),
        "z0_bits": z0_bits,
        "C_bits": C_bits,
        "r_exact": f"{r.numerator}/{r.denominator}",
        "r_sci": fmt_frac_sci(r),
        "pauli_classes_checked": n_pauli_classes,
        "pr_homogeneous_rank": pr_rank,
        "orthonormality_box_enclosure": [fmt_frac_sci(norm_lo, 8), fmt_frac_sci(norm_hi, 8)],
        "eta_sci": fmt_frac_sci(eta),
        "delta_sci": fmt_frac_sci(delta),
        "K2_sci": fmt_frac_sci(K2),
        "banach_self_map_over_r_sci": fmt_frac_sci(self_map_lhs / r),
        "banach_kappa_sci": fmt_frac_sci(kappa),
        "krawczyk_norm_inf_sci": fmt_frac_sci(krawczyk_inf),
        "krawczyk_max_rad_over_r_sci": fmt_frac_sci(krawczyk_rad_max / r),
        "time_q_span_s": round(dt_span, 3),
        "time_banach_krawczyk_s": round(dt_bk, 3),
        "time_total_s": round(dt_total, 3),
        "verified_zero_float_stdlib": True,
    }

    print(f"[PASS] t={t}, n={n} (m={m}) | cert={gz_bytes:,} B gz ({len(raw_bytes):,} B raw) | "
          f"Pauli Q-span: ALL {n_pauli_classes} classes (rank {pr_rank})")
    print(f"       z0_bits={z0_bits}, C_bits={C_bits}, r={r.numerator}/{r.denominator} ({result['r_sci']})")
    print(f"       eta={result['eta_sci']}, delta={result['delta_sci']} (<1), K2={result['K2_sci']}")
    print(f"       Banach:   self_map/r={result['banach_self_map_over_r_sci']} (<1), "
          f"kappa={result['banach_kappa_sci']} (<1)")
    print(f"       Krawczyk: ||I-CF'(X)||_inf={result['krawczyk_norm_inf_sci']} (<1), "
          f"max|K(X)-z0|/r={result['krawczyk_max_rad_over_r_sci']} (<1)")
    print(f"       Norm box: <0_L|0_L> in [{result['orthonormality_box_enclosure'][0]}, "
          f"{result['orthonormality_box_enclosure'][1]}], <0_L|1_L>==0 identically")
    print(f"       Wall time: Q-span={dt_span:.3f}s, Banach/Krawczyk={dt_bk:.3f}s, total={dt_total:.3f}s")
    return result


EXPECTED_UPPER_PAIRS = [(61, 4), (91, 5), (127, 6), (169, 7)]


def main():
    base = Path(__file__).resolve().parent
    args = sys.argv[1:]
    out_path = None
    explicit_paths = []
    i = 0
    while i < len(args):
        if args[i] == "--json-out" and i + 1 < len(args):
            out_path = Path(args[i + 1])
            i += 2
        else:
            explicit_paths.append(Path(args[i]))
            i += 1

    # Verify any explicit cert paths passed via CLI (subset mode), else require the complete
    # 4-certificate batch (n, t) in {(61, 4), (91, 5), (127, 6), (169, 7)}.
    subset_mode = bool(explicit_paths)
    if subset_mode:
        cert_paths = explicit_paths
        for p in cert_paths:
            if not p.is_file():
                raise SystemExit(f"ERROR: Explicit certificate not found: {p}")
    else:
        expected_paths = [
            base / f"exact_rational_cert_n{n}_t{t}.json.gz"
            for (n, t) in EXPECTED_UPPER_PAIRS
        ]
        missing = [p.name for p in expected_paths if not p.is_file()]
        if missing:
            raise SystemExit(
                f"ERROR: Default batch requires all {len(EXPECTED_UPPER_PAIRS)} certificates "
                f"{EXPECTED_UPPER_PAIRS}; missing in {base}: {missing}. "
                f"Pass explicit file paths to run in subset mode."
            )
        cert_paths = expected_paths

    # Verify zero third-party scientific packages are loaded in sys.modules!
    forbidden = {"numpy", "scipy", "mpmath", "sympy"}
    loaded_forbidden = forbidden.intersection(sys.modules.keys())
    assert not loaded_forbidden, f"Forbidden non-stdlib modules loaded: {loaded_forbidden}"

    print("=" * 84)
    print("INDEPENDENT ZERO-FLOAT PURE-PYTHON-STDLIB VERIFIER (OQP A41 UPPER BOUNDS)")
    print(f"Python {sys.version.split()[0]} | stdlib only | zero numpy/scipy/mpmath/floats")
    print("=" * 84)

    results = []
    t0 = time.perf_counter()
    for p in cert_paths:
        results.append(verify_certificate(p))
        print("-" * 84)

    total_wall = round(time.perf_counter() - t0, 3)
    assert not forbidden.intersection(sys.modules.keys())
    if not subset_mode:
        verified_pairs = [(r["n"], r["t"]) for r in results]
        assert verified_pairs == EXPECTED_UPPER_PAIRS, (
            f"Verified (n, t) batch mismatch: got {verified_pairs}, expected {EXPECTED_UPPER_PAIRS}"
        )
        print(f"ALL {len(results)}/{len(EXPECTED_UPPER_PAIRS)} EXPECTED CERTIFICATES "
              f"({EXPECTED_UPPER_PAIRS}) PASSED 100% ZERO-FLOAT PURE-STDLIB VERIFICATION "
              f"IN {total_wall:.3f}s!")
    else:
        verified_pairs = [(r["n"], r["t"]) for r in results]
        print(f"SUBSET MODE: {len(results)} EXPLICIT CERTIFICATE(S) ({verified_pairs}) PASSED "
              f"100% ZERO-FLOAT PURE-STDLIB VERIFICATION IN {total_wall:.3f}s!")

    if out_path is not None:
        out_path.write_text(json.dumps({
            "python_version": sys.version.split()[0],
            "stdlib_only_verified": True,
            "subset_mode": subset_mode,
            "expected_full_batch": EXPECTED_UPPER_PAIRS,
            "total_wall_s": total_wall,
            "certificates": results,
        }, indent=2))
        print(f"Saved verification results to {out_path}")


if __name__ == "__main__":
    main()
