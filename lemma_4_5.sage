# =============================================================================
# Discovering Lemma 4.5 (Explicit Eisenstein Decomposition of F_{m,5} for M=5)
# =============================================================================
# Run the cells from top to bottom in one SageMath kernel, or run directly via:
#     sage find_lemma_4_5.sage
#
# Goal:
#   Using ONLY ingredients available BEFORE Lemma 4.5 in the preprint
#   (Hurwitz class numbers, F_{m,5} = (H*theta_{m,5} + 1/2*Lambda_{1,m,5})|U_4,
#   character decomposition M_2(Gamma) = M_2(Gamma_0(100), 1) + M_2(Gamma_0(100), chi_5),
#   the explicit weight-2 Eisenstein basis E_2, E_2^{psi,phi}|V_t from Section 3.3
#   / Diamond-Shurman Theorem 4.6.2, the old/new cusp-form basis from Section 3.2,
#   and Sturm's bound from Theorem 3.3),
#   DISCOVER the explicit formulas (4.2)-(4.4) of Lemma 4.5 without assuming
#   beforehand which cusp forms or Eisenstein series vanish.
# =============================================================================


# %% Cell 1 — Parameters, subgroup Gamma_H(100), Sturm bound, and Hurwitz H(D)
from sage.all import *

M = ZZ(5)
LEVEL = ZZ(4 * M**2)          # 100
WEIGHT = ZZ(2)
MS = [0, 1, 2]                # m = 3, 4 follow from F_{-m,5} = F_{m,5}
NPREC = ZZ(80)                # cross-check precision beyond Sturm bound

# Even-weight modular forms on Gamma = Gamma_0(100) \cap Gamma_1(5) live on Gamma_H(100)
H_UNITS = [u for u in range(1, LEVEL)
           if gcd(ZZ(u), LEVEL) == 1 and u % M in (1, M - 1)]
GAMMA_H = GammaH(LEVEL, H_UNITS)
STURM_FULL = ZZ(WEIGHT * GAMMA_H.index() // 12)   # 2 * 360 / 12 = 60
STURM_CHAR = ZZ(WEIGHT * Gamma0(LEVEL).index() // 12)  # 2 * 180 / 12 = 30

print("M =", M, "level =", LEVEL, "weight =", WEIGHT)
print("[SL_2(Z) : Gamma_H(100)] =", GAMMA_H.index(),
      "-> weight-2 Sturm bound on M_2(Gamma) =", STURM_FULL)
print("[SL_2(Z) : Gamma_0(100)] =", Gamma0(LEVEL).index(),
      "-> weight-2 Sturm bound per character space =", STURM_CHAR)

_H_CACHE = {}

def hurwitz_H(D):
    """Exact Hurwitz class number H(D), with H(0) = -1/12."""
    D = ZZ(D)
    if D in _H_CACHE:
        return _H_CACHE[D]
    if D == 0:
        return QQ(-1) / 12
    if D < 0 or D % 4 not in (0, 3):
        return QQ(0)

    ans = QQ(0)
    a_max = ZZ(D // 3).isqrt()
    for a in range(1, a_max + 1):
        for b in range(-a, a + 1):
            num = b * b + D
            if num % (4 * a):
                continue
            c = num // (4 * a)
            if a > c:
                continue
            if (abs(b) == a or a == c) and b < 0:
                continue
            content = gcd(gcd(ZZ(a), ZZ(b)), ZZ(c))
            prim_D = D // (content * content)
            if prim_D == 3:
                ans += QQ(1) / 3
            elif prim_D == 4:
                ans += QQ(1) / 2
            else:
                ans += QQ(1)
    _H_CACHE[D] = ans
    return ans


# %% Cell 2 — Compute H_{m,5}(n), lambda_{1,m,5}(4n), F_{m,5}(n), and F_{m,5} x chi_0
def H_m5(m, n):
    """H_{m,5}(n) = sum_{t == m (mod 5)} H(4n - t^2)."""
    m, n = ZZ(m) % M, ZZ(n)
    if n < 0:
        return QQ(0)
    T = ZZ(4 * n).isqrt()
    return sum((hurwitz_H(4 * n - t * t)
                for t in range(-T, T + 1) if (t - m) % M == 0), QQ(0))

def lambda_1_m5(m, N):
    """lambda_{1,m,5}(N) from Section 3.6, counting +m and -m separately."""
    m, N = ZZ(m) % M, ZZ(N)
    if N <= 0:
        return QQ(0)
    ans = QQ(0)
    for d in divisors(N):
        d = ZZ(d)
        e = N // d
        if d > e or (d + e) % 2:
            continue
        t = (d + e) // 2
        s = (e - d) // 2
        if not (0 <= s < t):
            continue
        mult = int((t - m) % M == 0) + int((t + m) % M == 0)
        if mult:
            ans += (QQ(1) / 2 if s == 0 else QQ(1)) * mult * d
    return ans

def F_m5_coeff(m, n):
    """n-th holomorphic coefficient of F_{m,5} (Section 3.6, eq. (3.1))."""
    m, n = ZZ(m) % M, ZZ(n)
    if n < 0:
        return QQ(0)
    return H_m5(m, n) + QQ(1) / 2 * lambda_1_m5(m, 4 * n)

def chi0_10(n):
    """Principal character chi_0 modulo 10, extended by 0 at n = 0."""
    n = ZZ(n)
    return 1 if n > 0 and gcd(n, ZZ(10)) == 1 else 0

F_RAW = {m: [F_m5_coeff(m, n) for n in range(NPREC + 1)] for m in MS}
F_TWIST = {
    m: [QQ(chi0_10(n)) * F_RAW[m][n] for n in range(NPREC + 1)]
    for m in MS
}

for m in MS:
    print(f"F_{{{m},5}} x chi_0 (n=0..11):", F_TWIST[m][:12])


# %% Cell 3 — Explicit canonical Eisenstein basis of M_2(Gamma) (Section 3.3)
# Work over K = Q(i) so that all Dirichlet characters modulo 5 (1, chi_5, rho, rho_bar)
# take values in K.
K = CyclotomicField(4)
i = K.gen()
assert i**2 == -1

# Enumerate ALL primitive Dirichlet characters whose conductor divides 10
# (since uw | 100 and (psi*phi) is an even character modulo 5, u, w in {1, 5}).
G1 = DirichletGroup(1, K)
G5 = DirichletGroup(5, K)

triv1 = G1[0]
rho = [c for c in G5 if c(2) == i][0]        # quartic character: rho(2) = i
rho_bar = rho**3                             # conjugate: rho_bar(2) = -i
chi5 = rho**2                                # quadratic character: chi_5(2) = -1
triv5 = triv1.extend(5)

assert rho_bar(2) == -i and chi5(2) == -1 and rho * chi5 == rho_bar

PRIMITIVE_CHARS = [
    ("1",       triv1),
    ("chi_5",   chi5),
    ("rho",     rho),
    ("rho_bar", rho_bar),
]
for name, ch in PRIMITIVE_CHARS:
    assert ch.is_primitive()

def generalized_B2(phi):
    """Generalized Bernoulli number B_{2,phi} for a primitive character phi mod w."""
    w = ZZ(phi.modulus())
    return sum(K(phi(a)) * K(w) * K(bernoulli_polynomial(QQ(a) / w, 2))
               for a in range(1, w + 1))

assert generalized_B2(chi5) == K(4) / 5

def E2_t_column(t, nmax):
    """q-expansion of E_{2,t}(tau) = E_2(tau) - t * E_2(t*tau) in M_2(Gamma_0(100), 1)."""
    t = ZZ(t)
    col = [K(1 - t)]
    for n in range(1, nmax + 1):
        val = K(-24) * K(sigma(n, 1))
        if n % t == 0:
            val -= K(t) * K(-24) * K(sigma(n // t, 1))
        col.append(val)
    return col

def E2_psi_phi_Vt_column(psi_name, psi, phi_name, phi, t, nmax):
    """
    q-expansion of E_2^{psi,phi}|V_t from Section 3.3 (Diamond-Shurman Thm 4.6.2):
      E_2^{psi,phi}(tau) = (delta_{psi=1}/2) * L(-1, phi) + sum_{n>=1} sigma_1^{psi,phi}(n) q^n,
    where L(-1, phi) = -B_{2,phi} / 2.
    """
    t = ZZ(t)
    c0 = -generalized_B2(phi) / 4 if psi_name == "1" else K(0)
    col = [c0]
    for n in range(1, nmax + 1):
        if n % t != 0:
            col.append(K(0))
        else:
            m_idx = n // t
            s = sum(K(psi(m_idx // d)) * K(phi(d)) * K(d)
                    for d in divisors(m_idx))
            col.append(s)
    return col

EIS_COLS = []
EIS_LABELS = []

# Systematically generate ALL Eisenstein basis elements of
# M_2(Gamma_0(100), 1) (+) M_2(Gamma_0(100), chi_5) via Diamond-Shurman Theorem 4.6.2:
for psi_name, psi in PRIMITIVE_CHARS:
    for phi_name, phi in PRIMITIVE_CHARS:
        u = ZZ(psi.modulus())
        w = ZZ(phi.modulus())
        if LEVEL % (u * w) != 0:
            continue
        prod_mod5 = psi.extend(5) * phi.extend(5)
        if prod_mod5 == triv5:
            char_tag = "1"
        elif prod_mod5 == chi5:
            char_tag = "chi_5"
        else:
            continue  # odd character (rho or rho_bar), not in M_2(Gamma)

        if psi_name == "1" and phi_name == "1":
            # Trivial pair (1, 1): E_{2,t}(tau) = E_2(tau) - t*E_2(t*tau) for t | 100, t > 1
            for t in divisors(LEVEL):
                if t == 1:
                    continue
                EIS_COLS.append(E2_t_column(t, NPREC))
                EIS_LABELS.append({
                    "kind": "eis_E2",
                    "char": char_tag,
                    "family": "E_2",
                    "t": ZZ(t),
                    "name": f"E_{{2,{t}}}",
                })
        else:
            # Non-trivial primitive pair (psi, phi): E_2^{psi,phi}|V_t for t | (100 / (u*w))
            fam_name = f"E_2^{{{psi_name}, {phi_name}}}"
            for t in divisors(LEVEL // (u * w)):
                EIS_COLS.append(E2_psi_phi_Vt_column(psi_name, psi, phi_name, phi, t, NPREC))
                EIS_LABELS.append({
                    "kind": "eis_char",
                    "char": char_tag,
                    "family": fam_name,
                    "t": ZZ(t),
                    "name": f"{fam_name}|V_{t}",
                })

# Verify Eisenstein basis count matches Sage's theoretical dimensions
G5_Q = DirichletGroup(5, QQ)
EVEN_CHARS_Q = [c for c in G5_Q if c(-1) == 1]
MFORM_SPACES = [ModularForms(c.extend(LEVEL), WEIGHT) for c in EVEN_CHARS_Q]
EXPECTED_EIS_DIM = sum(sp.eisenstein_submodule().dimension() for sp in MFORM_SPACES)
EXPECTED_CUSP_DIM = sum(sp.cuspidal_submodule().dimension() for sp in MFORM_SPACES)
EXPECTED_DIM = EXPECTED_EIS_DIM + EXPECTED_CUSP_DIM

print(f"\nExplicit Eisenstein basis size: {len(EIS_COLS)} (expected {EXPECTED_EIS_DIM})")
assert len(EIS_COLS) == EXPECTED_EIS_DIM


# %% Cell 4 — Complete old/new cusp-form basis of S_2(Gamma) (Section 3.2)
# Constructed via newforms of level dividing 100, V_d-lifts, and field traces.
CUSP_COLS = []
CUSP_LABELS = []

for chi_q in EVEN_CHARS_Q:
    char_tag = "1" if chi_q.is_trivial() else "chi_5"
    cond = ZZ(chi_q.conductor())
    for level in divisors(LEVEL):
        level = ZZ(level)
        if level % cond != 0:
            continue
        if chi_q.is_trivial():
            if CuspForms(Gamma0(level), WEIGHT).dimension() == 0:
                continue
            nfs = Newforms(Gamma0(level), WEIGHT, names='z')
        else:
            eps_lvl = chi_q.extend(level)
            if CuspForms(eps_lvl, WEIGHT).dimension() == 0:
                continue
            nfs = Newforms(eps_lvl, WEIGHT, names='z')

        for orbit_idx, f in enumerate(nfs, 1):
            Kf = f.hecke_eigenvalue_field()
            alphas = [QQ(1)] if Kf == QQ else [Kf.gen()**j for j in range(Kf.degree())]
            qf = f.q_expansion(NPREC + 1)
            for d in divisors(LEVEL // level):
                d = ZZ(d)
                for j_a, alpha in enumerate(alphas):
                    col = [K(0)] * (NPREC + 1)
                    for n in range(1, NPREC + 1):
                        if n % d == 0:
                            val = Kf(alpha) * Kf(qf[n // d])
                            col[n] = K(QQ(val) if Kf == QQ else QQ(val.trace()))
                    CUSP_COLS.append(col)
                    CUSP_LABELS.append({
                        "kind": "cusp",
                        "char": char_tag,
                        "level": level,
                        "orbit": orbit_idx,
                        "V": d,
                        "trace_idx": j_a,
                        "name": f"cusp({char_tag}, N={level}, orb={orbit_idx}, V_{d}, tr_{j_a})",
                    })

print(f"Complete cusp-form basis size:  {len(CUSP_COLS)} (expected {EXPECTED_CUSP_DIM})")
assert len(CUSP_COLS) == EXPECTED_CUSP_DIM


# %% Cell 5 — Solve in M_2(Gamma) via Sturm bound and DISCOVER Lemma 4.5!
ALL_COLS = EIS_COLS + CUSP_COLS
ALL_LABELS = EIS_LABELS + CUSP_LABELS

BASIS_MAT = matrix(K, ALL_COLS).transpose()                 # (NPREC+1) x 48 over Q(i)
SOLVE_MAT = BASIS_MAT.matrix_from_rows(list(range(STURM_FULL + 1)))  # 61 x 48

print(f"\nCombined M_2(Gamma) basis: {len(ALL_COLS)} columns (expected {EXPECTED_DIM}), "
      f"rank through q^{STURM_FULL} = {SOLVE_MAT.rank()}")
assert len(ALL_COLS) == EXPECTED_DIM
assert SOLVE_MAT.rank() == EXPECTED_DIM

DISCOVERED_LEMMA_4_5 = {}

for m in MS:
    target_full = vector(K, [K(c) for c in F_TWIST[m]])
    target_sturm = target_full[:STURM_FULL + 1]

    # Exact solve over Q(i) using Sturm bound q^60
    sol = SOLVE_MAT.solve_right(target_sturm)

    # Cross-check all coefficients through q^80
    recon = BASIS_MAT * sol
    assert recon == target_full, f"Mismatch for m={m} beyond Sturm bound!"

    print(f"\n==================== DISCOVERY FOR m = {m} ====================")
    print(f"Exact identity in M_2(Gamma_H(100)) verified through q^{STURM_FULL} "
          f"(and cross-checked through q^{NPREC}).")

    # 1. Check whether ANY cusp form contributes
    cusp_nonzero = [(lbl["name"], coeff)
                    for lbl, coeff in zip(ALL_LABELS, sol)
                    if lbl["kind"] == "cusp" and coeff != 0]
    print("Non-zero cusp-form terms:", cusp_nonzero if cusp_nonzero else "NONE (all 0)")

    # 2. Extract the exact formula for gcd(n, 10) = 1:
    #    - Every E_{2,t}(tau) = E_2(tau) - t*E_2(t*tau) with t | 100, t > 1
    #      satisfies a_n(E_{2,t}) = a_n(E_2) whenever gcd(n, 10) = 1 (since t \nmid n).
    #    - Every E_2^{psi,phi}|V_t with t > 1 has t | 100 => gcd(t, 10) > 1,
    #      so a_n(E_2^{psi,phi}|V_t) = 0 whenever gcd(n, 10) = 1.
    #    - Only t = 1 lifts of E_2^{psi,phi} survive at gcd(n, 10) = 1!
    coprime_formula = {}
    for lbl, coeff in zip(ALL_LABELS, sol):
        if coeff == 0 or lbl["kind"] == "cusp":
            continue
        if lbl["kind"] == "eis_E2":
            coprime_formula["E_2"] = coprime_formula.get("E_2", K(0)) + coeff
        elif lbl["kind"] == "eis_char" and lbl["t"] == 1:
            fam = lbl["family"]
            coprime_formula[fam] = coprime_formula.get(fam, K(0)) + coeff

    # Clean out any zero entries
    coprime_formula = {fam: c for fam, c in coprime_formula.items() if c != 0}
    DISCOVERED_LEMMA_4_5[m] = coprime_formula

    terms = [f"({c}) * a_n({fam})" for fam, c in coprime_formula.items()]
    print(f"\nDiscovered Lemma 4.5 formula for gcd(n, 10) = 1:")
    print(f"  F_{{{m},5}}(n) = " + "\n              + ".join(terms))


# %% Cell 6 — Automatically deduce A_m(r) (Corollary 4.7 / Table 3) from Lemma 4.5
print("\n==================== DEDUCED TABLE OF A_m(r) ====================")
print("Using a_n(E_2) = -24*sigma(n) and a_n(E_2^{phi,phi}) = phi(n)*sigma(n):")

char_map = {
    "E_2":               lambda r: K(-24),
    "E_2^{chi_5, chi_5}": lambda r: K(chi5(r)),
    "E_2^{rho, rho}":     lambda r: K(rho(r)),
    "E_2^{rho_bar, rho_bar}": lambda r: K(rho_bar(r)),
}

print("  m |  r=1   |  r=2   |  r=3   |  r=4")
print("----+--------+--------+--------+--------")
for m in MS:
    vals = []
    for r in [1, 2, 3, 4]:
        val = sum(c * char_map[fam](r) for fam, c in DISCOVERED_LEMMA_4_5[m].items())
        assert val in QQ
        vals.append(QQ(val))
    print(f"  {m} | {str(vals[0]):6s} | {str(vals[1]):6s} | {str(vals[2]):6s} | {str(vals[3]):6s}")
