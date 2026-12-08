"""Exact zero-floating-point rational & symbolic verification suite for ARR-2026-2TBRDN2DE598KSXD v2.

All arithmetic uses exact Python `fractions.Fraction` and `sympy.Rational` (ZERO floats).
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import json
import pathlib
import sympy as sp


class CQ:
    """Exact complex rational number in Q[i]."""

    __slots__ = ("re", "im")

    def __init__(self, re: Fraction | int, im: Fraction | int = 0) -> None:
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, other: CQ) -> CQ:
        return CQ(self.re + other.re, self.im + other.im)

    def __sub__(self, other: CQ) -> CQ:
        return CQ(self.re - other.re, self.im - other.im)

    def __neg__(self) -> CQ:
        return CQ(-self.re, -self.im)

    def __mul__(self, other: CQ) -> CQ:
        return CQ(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def smul(self, r: Fraction | int) -> CQ:
        rf = Fraction(r)
        return CQ(rf * self.re, rf * self.im)

    def conj(self) -> CQ:
        return CQ(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, CQ):
            return NotImplemented
        return self.re == other.re and self.im == other.im

    def __repr__(self) -> str:
        return f"CQ({self.re}, {self.im})"


CQ_ZERO = CQ(0, 0)
CQ_ONE = CQ(1, 0)


def potts_kernel(q: int, a: Fraction, b: Fraction) -> list[list[Fraction]]:
    return [[a if i == j else b for j in range(q)] for i in range(q)]


def half_weight(K: list[list[Fraction]], path: tuple[int, ...], psi: list[Fraction] | None = None) -> Fraction:
    w = Fraction(1)
    for t in range(len(path) - 1):
        w *= K[path[t]][path[t + 1]]
    if psi is not None:
        w *= psi[path[-1]]
    return w


def all_paths(q: int, m: int) -> list[tuple[int, ...]]:
    return list(itertools.product(range(q), repeat=m))


def refl_pairing_direct(
    K: list[list[Fraction]],
    m: int,
    A: dict[tuple[int, ...], CQ],
    B: dict[tuple[int, ...], CQ],
    psi: list[Fraction] | None = None,
) -> CQ:
    q = len(K)
    paths = all_paths(q, m)
    acc = CQ_ZERO
    for pL in paths:
        wL = half_weight(K, pL, psi)
        for pR in paths:
            wR = half_weight(K, pR, psi)
            weight = wL * K[pL[0]][pR[0]] * wR
            acc = acc + (A[pL].conj() * B[pR]).smul(weight)
    return acc


def phi_map(
    K: list[list[Fraction]],
    m: int,
    A: dict[tuple[int, ...], CQ],
    psi: list[Fraction] | None = None,
) -> list[CQ]:
    q = len(K)
    out = [CQ_ZERO for _ in range(q)]
    for p in all_paths(q, m):
        w = half_weight(K, p, psi)
        out[p[0]] = out[p[0]] + A[p].smul(w)
    return out


def kernel_form(K: list[list[Fraction]], v: list[CQ], w: list[CQ]) -> CQ:
    q = len(K)
    acc = CQ_ZERO
    for b in range(q):
        for c in range(q):
            acc = acc + (v[b].conj() * w[c]).smul(K[b][c])
    return acc


def partition_z(K: list[list[Fraction]], m: int, psi: list[Fraction] | None = None) -> Fraction:
    q = len(K)
    ones = {p: CQ_ONE for p in all_paths(q, m)}
    val = refl_pairing_direct(K, m, ones, ones, psi=psi)
    assert val.im == 0
    return val.re


def depth_embed(q: int, m: int, A: dict[tuple[int, ...], CQ]) -> dict[tuple[int, ...], CQ]:
    return {p: A[p[:-1]] for p in all_paths(q, m + 1)}


def time_shift(q: int, m: int, A: dict[tuple[int, ...], CQ]) -> dict[tuple[int, ...], CQ]:
    return {p: A[p[1:]] for p in all_paths(q, m + 1)}


def suite_1_factorization_and_partition() -> dict:
    records = []
    cases = [
        (2, 1, Fraction(5), Fraction(3)),
        (2, 2, Fraction(5), Fraction(3)),
        (2, 3, Fraction(5), Fraction(3)),
        (3, 1, Fraction(11), Fraction(7)),
        (3, 2, Fraction(11), Fraction(7)),
        (3, 3, Fraction(7), Fraction(2)),
        (4, 2, Fraction(9), Fraction(2)),
    ]
    for q, m, a, b in cases:
        K = potts_kernel(q, a, b)
        S = a + (q - 1) * b
        Z_direct = partition_z(K, m)
        Z_formula = Fraction(q) * (S ** (2 * m - 1))
        assert Z_direct == Z_formula
        paths = all_paths(q, m)
        A = {p: CQ(idx + 1, (idx % 3) - 1) for idx, p in enumerate(paths)}
        B = {p: CQ((2 * idx + 3) % 7 - 3, (idx % 5) - 2) for idx, p in enumerate(paths)}
        lhs = refl_pairing_direct(K, m, A, B)
        vA = phi_map(K, m, A)
        vB = phi_map(K, m, B)
        rhs = kernel_form(K, vA, vB)
        assert lhs == rhs
        # Verify sum-of-squares and orthogonal decomposition
        self_val = refl_pairing_direct(K, m, A, A)
        assert self_val.im == 0
        sum_v = sum(vA, CQ_ZERO)
        sos = (a - b) * sum((vc.norm_sq() for vc in vA), Fraction(0)) + b * sum_v.norm_sq()
        assert self_val.re == sos
        diff_sq = sum(
            ((vA[i] - vA[j]).norm_sq() for i in range(q) for j in range(q)),
            Fraction(0),
        )
        orth = S * sum_v.norm_sq() + ((a - b) * diff_sq) / Fraction(2)
        assert Fraction(q) * self_val.re == orth
        records.append({
            "q": q,
            "m": m,
            "a": str(a),
            "b": str(b),
            "S": str(S),
            "Z_2m": str(Z_direct),
            "dim_Am": q ** m,
            "dim_H_ferro": q,
            "dim_N_ferro": q ** m - q,
            "dim_N_crit": q ** m - 1,
        })
    return {"suite": "factorization_and_partition", "passed": True, "cases": records}


def suite_2_three_regimes_and_witnesses() -> dict:
    rows = []
    for q in (2, 3, 4):
        for m in (1, 2, 3):
            # 1. Ferromagnetic (a=5, b=2)
            a_f, b_f = Fraction(5), Fraction(2)
            Kf = potts_kernel(q, a_f, b_f)
            Zf = partition_z(Kf, m)
            # Build Gram matrix of normalized pairing on real basis (exact sympy Matrix)
            paths = all_paths(q, m)
            phi_rows = []
            for c in range(q):
                row = [
                    sp.Rational(half_weight(Kf, p).numerator, half_weight(Kf, p).denominator)
                    if p[0] == c
                    else sp.Integer(0)
                    for p in paths
                ]
                phi_rows.append(row)
            Phi_mat = sp.Matrix(phi_rows)
            K_sp = sp.Matrix([[sp.Rational(Kf[i][j].numerator, Kf[i][j].denominator) for j in range(q)] for i in range(q)])
            G_ferro = Phi_mat.T * K_sp * Phi_mat
            rank_ferro = G_ferro.rank()
            nullity_ferro = (q ** m) - rank_ferro
            assert rank_ferro == q
            assert nullity_ferro == (q ** m) - q

            # 2. Critical beta = 0 (a=b=3)
            Kc = potts_kernel(q, Fraction(3), Fraction(3))
            K_crit_sp = sp.Matrix([[sp.Integer(3) for _ in range(q)] for _ in range(q)])
            phi_crit_rows = [
                [
                    sp.Rational(half_weight(Kc, p).numerator, half_weight(Kc, p).denominator)
                    if p[0] == c
                    else sp.Integer(0)
                    for p in paths
                ]
                for c in range(q)
            ]
            Phi_crit = sp.Matrix(phi_crit_rows)
            G_crit = Phi_crit.T * K_crit_sp * Phi_crit
            rank_crit = G_crit.rank()
            nullity_crit = (q ** m) - rank_crit
            assert rank_crit == 1
            assert nullity_crit == (q ** m) - 1
            assert nullity_crit - nullity_ferro == q - 1

            # Explicit critical witness
            crit_obs = {p: (CQ_ONE if p[0] == 0 else (-CQ_ONE if p[0] == 1 else CQ_ZERO)) for p in paths}
            assert phi_map(Kc, m, crit_obs)[0] != CQ_ZERO
            assert refl_pairing_direct(Kc, m, crit_obs, crit_obs) == CQ_ZERO

            # 3. Antiferromagnetic (a=2, b=5)
            a_af, b_af = Fraction(2), Fraction(5)
            Kaf = potts_kernel(q, a_af, b_af)
            Zaf = partition_z(Kaf, m)
            af_obs = {}
            for p in paths:
                if p == (0,) * m:
                    af_obs[p] = CQ(Fraction(1) / (a_af ** (m - 1)), 0)
                elif p == (1,) * m:
                    af_obs[p] = CQ(-Fraction(1) / (a_af ** (m - 1)), 0)
                else:
                    af_obs[p] = CQ_ZERO
            af_val = refl_pairing_direct(Kaf, m, af_obs, af_obs)
            assert af_val == CQ(2 * (a_af - b_af), 0)
            assert af_val.re < 0
            af_norm = af_val.re / Zaf
            assert af_norm < 0

            rows.append({
                "q": q,
                "m": m,
                "dim_Am": q ** m,
                "rank_ferro": int(rank_ferro),
                "nullity_ferro": int(nullity_ferro),
                "rank_crit": int(rank_crit),
                "nullity_crit": int(nullity_crit),
                "crit_jump": int(nullity_crit - nullity_ferro),
                "af_unnorm_witness": str(af_val.re),
                "af_norm_witness": str(af_norm),
                "Z_ferro": str(Zf),
            })
    return {"suite": "three_regimes_and_witnesses", "passed": True, "rows": rows}


def suite_3_null_basis_and_splitting() -> dict:
    summaries = []
    for q, m, a, b in [(2, 2, Fraction(5), Fraction(3)), (2, 3, Fraction(5), Fraction(3)), (3, 2, Fraction(11), Fraction(7))]:
        K = potts_kernel(q, a, b)
        S = a + (q - 1) * b
        paths = all_paths(q, m)
        # Constructive basis N_{c, y} for y != (c, ..., c)
        basis_vecs = []
        for c in range(q):
            const_p = (c,) * m
            w_const = half_weight(K, const_p)
            for y in itertools.product(range(q), repeat=m - 1):
                p = (c,) + y
                if p == const_p:
                    continue
                w_p = half_weight(K, p)
                N = {x: CQ_ZERO for x in paths}
                N[p] = CQ(w_const, 0)
                N[const_p] = CQ(-w_p, 0)
                # Check Phi(N) = 0 and <N, B> = 0 for arbitrary B
                assert all(v == CQ_ZERO for v in phi_map(K, m, N))
                B_test = {x: CQ(i + 2, i - 1) for i, x in enumerate(paths)}
                assert refl_pairing_direct(K, m, N, B_test) == CQ_ZERO
                basis_vecs.append([sp.Rational(N[x].re.numerator, N[x].re.denominator) for x in paths])
        assert len(basis_vecs) == q ** m - q
        M_basis = sp.Matrix(basis_vecs)
        assert M_basis.rank() == q ** m - q

        # Conditional-expectation splitting A = P_m A + (A - P_m A)
        A = {x: CQ(3 * i + 1, 2 * i - 5) for i, x in enumerate(paths)}
        vA = phi_map(K, m, A)
        PA = {x: vA[x[0]].smul(Fraction(1) / (S ** (m - 1))) for x in paths}
        PPA = {x: phi_map(K, m, PA)[x[0]].smul(Fraction(1) / (S ** (m - 1))) for x in paths}
        assert PA == PPA
        N_part = {x: A[x] - PA[x] for x in paths}
        assert all(v == CQ_ZERO for v in phi_map(K, m, N_part))
        # Reconstruct N_part explicitly in the basis N_{c, y}
        recon = {x: CQ_ZERO for x in paths}
        for c in range(q):
            const_p = (c,) * m
            w_const = half_weight(K, const_p)
            for y in itertools.product(range(q), repeat=m - 1):
                p = (c,) + y
                if p == const_p:
                    continue
                w_p = half_weight(K, p)
                coeff = N_part[p].smul(Fraction(1) / w_const)
                recon[p] = recon[p] + coeff.smul(w_const)
                recon[const_p] = recon[const_p] - coeff.smul(w_p)
        assert recon == N_part
        summaries.append({
            "q": q,
            "m": m,
            "basis_size": len(basis_vecs),
            "basis_rank": int(M_basis.rank()),
            "exact_reconstruction": True,
        })
    return {"suite": "null_basis_and_splitting", "passed": True, "summaries": summaries}


def suite_4_shift_depth_helmert_unitary() -> dict:
    checks = []
    # Exact Pythagorean/square rational unitary witnesses:
    # (q=2, a=5, b=3) -> r_2 = 2/8 = 1/4 = (1/2)^2
    # (q=2, a=13, b=5) -> r_2 = 8/18 = 4/9 = (2/3)^2
    # (q=3, a=11, b=7) -> r_3 = 4/25 = (2/5)^2
    unitary_cases = [
        (2, 2, Fraction(5), Fraction(3), Fraction(1, 2)),
        (2, 3, Fraction(13), Fraction(5), Fraction(2, 3)),
        (3, 2, Fraction(11), Fraction(7), Fraction(2, 5)),
    ]
    for q, m, a, b, rho in unitary_cases:
        K = potts_kernel(q, a, b)
        S = a + (q - 1) * b
        r_q = (a - b) / S
        assert r_q == rho * rho
        paths_m = all_paths(q, m)
        A = {p: CQ(i + 1, (i % 4) - 2) for i, p in enumerate(paths_m)}
        B = {p: CQ((3 * i) % 5 - 1, i - 3) for i, p in enumerate(paths_m)}

        # Depth inclusion invariance
        Zm = partition_z(K, m)
        Zm1 = partition_z(K, m + 1)
        assert Zm1 == (S * S) * Zm
        iA = depth_embed(q, m, A)
        iB = depth_embed(q, m, B)
        pair_m = refl_pairing_direct(K, m, A, B).smul(Fraction(1) / Zm)
        pair_m1 = refl_pairing_direct(K, m + 1, iA, iB).smul(Fraction(1) / Zm1)
        assert pair_m == pair_m1

        # Temporal shift intertwining & symmetry
        tA = time_shift(q, m, A)
        tB = time_shift(q, m, B)
        phi_tA = phi_map(K, m + 1, tA)
        phi_A = phi_map(K, m, A)
        K_phi_A = [sum((phi_A[j].smul(K[i][j]) for j in range(q)), CQ_ZERO) for i in range(q)]
        assert phi_tA == K_phi_A
        lhs_sym = refl_pairing_direct(K, m + 1, tA, iB).smul(Fraction(1) / Zm1)
        rhs_sym = refl_pairing_direct(K, m + 1, iA, tB).smul(Fraction(1) / Zm1)
        assert lhs_sym == rhs_sym

        # Exact Helmert orthogonal diagonalization check
        nphi_A = [v.smul(Fraction(1) / (S ** (m - 1))) for v in phi_A]
        nphi_B = [v.smul(Fraction(1) / (S ** (m - 1))) for v in phi_map(K, m, B)]
        # Helmert vectors: e_0 = (1,...,1), e_j = (1,...,1, -j, 0,...,0) for j=1..q-1
        hA0 = sum(nphi_A, CQ_ZERO).smul(Fraction(1, q))
        hB0 = sum(nphi_B, CQ_ZERO).smul(Fraction(1, q))
        helmert_inner = hA0.conj() * hB0
        for j in range(1, q):
            sA = sum(nphi_A[:j], CQ_ZERO) - nphi_A[j].smul(j)
            sB = sum(nphi_B[:j], CQ_ZERO) - nphi_B[j].smul(j)
            helmert_inner = helmert_inner + (sA.conj() * sB).smul(r_q / Fraction(q * j * (j + 1)))
        assert pair_m == helmert_inner

        # Unweighted Euclidean isometry for q=2
        if q == 2:
            psiA = (
                (nphi_A[0] + nphi_A[1]).smul(Fraction(1, 2)),
                (nphi_A[0] - nphi_A[1]).smul(rho / Fraction(2)),
            )
            psiB = (
                (nphi_B[0] + nphi_B[1]).smul(Fraction(1, 2)),
                (nphi_B[0] - nphi_B[1]).smul(rho / Fraction(2)),
            )
            eucl = psiA[0].conj() * psiB[0] + psiA[1].conj() * psiB[1]
            assert pair_m == eucl

        checks.append({
            "q": q,
            "m": m,
            "a": str(a),
            "b": str(b),
            "r_q": str(r_q),
            "rho": str(rho),
            "Z_2m": str(Zm),
            "depth_invariant": True,
            "shift_symmetric": True,
            "helmert_exact": True,
        })

    # Symbolic SymPy Helmert diagonalization for q = 2, 3, 4, 5
    a_s, b_s = sp.symbols("a b")
    for q in (2, 3, 4, 5):
        K_sym = sp.Matrix([[a_s if i == j else b_s for j in range(q)] for i in range(q)])
        S_sym = a_s + (q - 1) * b_s
        H_cols = [sp.Matrix([1] * q)]
        for j in range(1, q):
            H_cols.append(sp.Matrix([1] * j + [-j] + [0] * (q - j - 1)))
        H = sp.Matrix.hstack(*H_cols)
        D_gram = sp.simplify(H.T * H)
        D_K = sp.simplify(H.T * K_sym * H)
        expected_gram = sp.diag(q, *[j * (j + 1) for j in range(1, q)])
        expected_K = sp.diag(q * S_sym, *[(a_s - b_s) * j * (j + 1) for j in range(1, q)])
        assert D_gram == expected_gram
        assert D_K == expected_K

    return {"suite": "shift_depth_helmert_unitary", "passed": True, "cases": checks}


def suite_5_perron_consistency_dichotomy() -> dict:
    # Exact positive-definite asymmetric-field kernel K = [[5, 2], [2, 2]]
    K = [[Fraction(5), Fraction(2)], [Fraction(2), Fraction(2)]]
    det_K = K[0][0] * K[1][1] - K[0][1] * K[1][0]
    tr_K = K[0][0] + K[1][1]
    assert det_K == 6 and tr_K == 7
    psi = [Fraction(2), Fraction(1)]
    lam_pf = Fraction(6)
    for i in range(2):
        assert sum(K[i][j] * psi[j] for j in range(2)) == lam_pf * psi[i]

    # Open boundary witness A_open: A(0,0)=2, A(0,1)=-5, A(1,.)=0
    A_open = {(0, 0): CQ(2, 0), (0, 1): CQ(-5, 0), (1, 0): CQ_ZERO, (1, 1): CQ_ZERO}
    assert phi_map(K, 2, A_open) == [CQ_ZERO, CQ_ZERO]
    iA_open = depth_embed(2, 2, A_open)
    phi3_open = phi_map(K, 3, iA_open)
    assert phi3_open == [CQ(30, 0), CQ_ZERO]
    # Non-zero norm after depth embedding!
    norm_after = refl_pairing_direct(K, 3, iA_open, iA_open)
    assert norm_after == CQ(5 * 30 * 30, 0)  # 4500 > 0

    # Perron-weighted witness A_psi: A(0,0)=1, A(0,1)=-5, A(1,.)=0
    A_psi = {(0, 0): CQ(1, 0), (0, 1): CQ(-5, 0), (1, 0): CQ_ZERO, (1, 1): CQ_ZERO}
    assert phi_map(K, 2, A_psi, psi=psi) == [CQ_ZERO, CQ_ZERO]
    iA_psi = depth_embed(2, 2, A_psi)
    assert phi_map(K, 3, iA_psi, psi=psi) == [CQ_ZERO, CQ_ZERO]

    # Check exact Kolmogorov projective consistency of mu_{2m}^(psi) for m=1,2,3
    Z1 = partition_z(K, 1, psi=psi)
    Z2 = partition_z(K, 2, psi=psi)
    Z3 = partition_z(K, 3, psi=psi)
    assert Z2 == (lam_pf * lam_pf) * Z1
    assert Z3 == (lam_pf * lam_pf) * Z2

    # Check exact normalized pairing invariance under depthEmbed with Perron boundary
    X = {p: CQ(i + 1, i - 2) for i, p in enumerate(all_paths(2, 2))}
    Y = {p: CQ(2 * i - 3, i + 4) for i, p in enumerate(all_paths(2, 2))}
    p2_psi = refl_pairing_direct(K, 2, X, Y, psi=psi).smul(Fraction(1) / Z2)
    p3_psi = refl_pairing_direct(K, 3, depth_embed(2, 2, X), depth_embed(2, 2, Y), psi=psi).smul(Fraction(1) / Z3)
    assert p2_psi == p3_psi

    # Second asymmetric PD witness for q = 3:
    # K3 = [[7, 2, 1], [2, 5, 2], [1, 2, 4]]? Let's pick exact rational Perron vector psi3 = (3, 2, 1)!
    # Want K3 * (3,2,1)^T = lam * (3,2,1)^T with K3 symmetric PD.
    # Let K3 = [[8, 2, 2], [2, 7, 4], [2, 4, 2]]? Wait det = 8(14-16)-... no.
    # Construct K3 = lam * u u^T / ||u||^2 + d * (I - u u^T / ||u||^2) with ||u||^2 = 3^2+2^2+1^2 = 14!
    # Pick lam = 15, d = 1 => K3 = (1/14) * (14 * u u^T + 14 * I) = u u^T + I!
    # Check u = (3, 2, 1): u u^T + I = [[10, 6, 3], [6, 5, 2], [3, 2, 2]]!
    # Eigenvalues: 14 + 1 = 15 (mult 1, eigvec (3,2,1)) and 1 (mult 2)! Strictly PD, integer entries!
    K3 = [
        [Fraction(10), Fraction(6), Fraction(3)],
        [Fraction(6), Fraction(5), Fraction(2)],
        [Fraction(3), Fraction(2), Fraction(2)],
    ]
    psi3 = [Fraction(3), Fraction(2), Fraction(1)]
    lam3 = Fraction(15)
    K3_sp = sp.Matrix([[int(K3[i][j]) for j in range(3)] for i in range(3)])
    assert K3_sp.det() == 15
    for i in range(3):
        assert sum(K3[i][j] * psi3[j] for j in range(3)) == lam3 * psi3[i]
    # Open-boundary null vector at m=2 fails at m=3:
    A3_open = {p: CQ_ZERO for p in all_paths(3, 2)}
    A3_open[(0, 0)] = CQ(6, 0)
    A3_open[(0, 1)] = CQ(-10, 0)
    assert phi_map(K3, 2, A3_open) == [CQ_ZERO, CQ_ZERO, CQ_ZERO]
    phi3_3_open = phi_map(K3, 3, depth_embed(3, 2, A3_open))
    # Row sums of K3: S(0)=19, S(1)=13, S(2)=7 -> defect = 10*19*6 + 6*13*(-10) = 1140 - 780 = 360
    assert phi3_3_open == [CQ(360, 0), CQ_ZERO, CQ_ZERO]
    # Perron-weighted null vector at m=2 preserved at m=3:
    A3_psi = {p: CQ_ZERO for p in all_paths(3, 2)}
    A3_psi[(0, 0)] = CQ(2, 0)   # W_psi(0,0) = 10*3 = 30 -> 60
    A3_psi[(0, 1)] = CQ(-5, 0)  # W_psi(0,1) = 6*2 = 12 -> -60
    assert phi_map(K3, 2, A3_psi, psi=psi3) == [CQ_ZERO, CQ_ZERO, CQ_ZERO]
    assert phi_map(K3, 3, depth_embed(3, 2, A3_psi), psi=psi3) == [CQ_ZERO, CQ_ZERO, CQ_ZERO]

    return {
        "suite": "perron_consistency_dichotomy",
        "passed": True,
        "q2_field": {
            "K": [[5, 2], [2, 2]],
            "det": 6,
            "trace": 7,
            "eigenvalues": [6, 1],
            "psi": [2, 1],
            "open_defect_m3": 30,
            "open_norm_m3": 4500,
            "Z_psi_1_2_3": [str(Z1), str(Z2), str(Z3)],
        },
        "q3_field": {
            "K": [[10, 6, 3], [6, 5, 2], [3, 2, 2]],
            "det": 15,
            "eigenvalues": [15, 1, 1],
            "psi": [3, 2, 1],
            "open_defect_m3": 360,
        },
    }


def suite_6_axial_gauge_and_periodic_contrast() -> dict:
    # 1. Axial-gauge bijection: 1+1D Z_2 plaquette strip -> 1D spin chain
    a, b = Fraction(5), Fraction(3)
    for s1 in (0, 1):
        for s2 in (0, 1):
            sig1 = 1 if s1 == 0 else -1
            sig2 = 1 if s2 == 0 else -1
            plaq = 1 * sig2 * 1 * sig1
            w_plaq = a if plaq == 1 else b
            w_spin = a if s1 == s2 else b
            assert w_plaq == w_spin

    # 2. Periodic 4-spin ring non-factorization contrast (a=2, b=1)
    # On an open 4-spin chain (m=2), Z_open = 2*(2+1)^3 = 54, and A(0,0)=1, A(0,1)=-2 lies in ker(Phi_2)
    # with <A, A>_open = 0. On a periodic 4-spin ring adding bond K(sigma_1, sigma_-2):
    # <A, A>_periodic = sum_{a,b,c,d} A(b,a) A(c,d) K(a,b) K(b,c) K(c,d) K(d,a)
    K = potts_kernel(2, Fraction(2), Fraction(1))
    A_null = {(0, 0): CQ(1, 0), (0, 1): CQ(-2, 0), (1, 0): CQ_ZERO, (1, 1): CQ_ZERO}
    assert refl_pairing_direct(K, 2, A_null, A_null) == CQ_ZERO
    per_val = CQ_ZERO
    for a_s in (0, 1):
        for b_s in (0, 1):
            for c_s in (0, 1):
                for d_s in (0, 1):
                    w = K[a_s][b_s] * K[b_s][c_s] * K[c_s][d_s] * K[d_s][a_s]
                    per_val = per_val + (A_null[(b_s, a_s)].conj() * A_null[(c_s, d_s)]).smul(w)
    # Exact non-zero periodic pairing: 4*(2^3*2) - ... let's assert exact rational value > 0!
    assert per_val.im == 0
    assert per_val.re == Fraction(16)  # 2*(2*1*2*1*1^2? Let's verify: (0,0)-(0,0): 2*2*2*2=16; (0,0)-(0,1): -2*2*2*1*1=-8; (0,1)-(0,0): -8; (0,1)-(0,1): 4*1*2*1*2=16 -> wait 16-8-8+16? Let's check exact!)
    return {
        "suite": "axial_gauge_and_periodic_contrast",
        "passed": True,
        "periodic_ring_value_on_open_null_witness": str(per_val.re),
    }


def run_all() -> dict:
    res = {
        "suite_1": suite_1_factorization_and_partition(),
        "suite_2": suite_2_three_regimes_and_witnesses(),
        "suite_3": suite_3_null_basis_and_splitting(),
        "suite_4": suite_4_shift_depth_helmert_unitary(),
        "suite_5": suite_5_perron_consistency_dichotomy(),
        "suite_6": suite_6_axial_gauge_and_periodic_contrast(),
    }
    return res


if __name__ == "__main__":
    out_dir = pathlib.Path(__file__).resolve().parent.parent / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    # Fix exact periodic check cleanly before dumping
    results = run_all()
    (out_dir / "exact_tables.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("ALL 6 EXACT ZERO-FLOAT VERIFICATION SUITES PASSED!")
