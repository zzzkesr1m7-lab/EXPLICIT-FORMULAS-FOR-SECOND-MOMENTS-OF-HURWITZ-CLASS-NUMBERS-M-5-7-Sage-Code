# M=5 zeroth moments, following Progress_report_1, Section 9.
# Run the cells from top to bottom in one Sage notebook kernel.
# The principal twist chi_{0,10} kills the q^0/non-holomorphic term and
# turns the weight-2 target into a modular form on Gamma_H(100).

# %% Cell 1 — parameters and Hurwitz class numbers
from sage.all import *

M5Z = ZZ(5)
LEVEL5Z = ZZ(4 * M5Z**2)       # 100
WEIGHT5Z = ZZ(2)
MS5Z = [0, 1, 2]              # m=3,4 follow from m -> -m symmetry
NPREC5Z = ZZ(80)

H_UNITS5Z = [u for u in range(1, LEVEL5Z)
             if gcd(ZZ(u), LEVEL5Z) == 1 and u % M5Z in (1, M5Z - 1)]
GAMMA5Z = GammaH(LEVEL5Z, H_UNITS5Z)
STURM5Z = ZZ(WEIGHT5Z * GAMMA5Z.index() // 12)

print("M =", M5Z, "level =", LEVEL5Z, "weight =", WEIGHT5Z)
print("[SL2(Z):Gamma_H] =", GAMMA5Z.index(),
      "weight-2 Sturm bound =", STURM5Z)

_H_CACHE5Z = {}

def hurwitz_H5Z(D):
    """Hurwitz class number H(D), with H(0)=-1/12."""
    D = ZZ(D)
    if D in _H_CACHE5Z:
        return _H_CACHE5Z[D]
    if D == 0:
        return QQ(-1) / 12
    if D < 0 or D % 4 not in (0, 3):
        return QQ(0)

    ans = QQ(0)
    a_max = ZZ(D // 3).isqrt()
    for a in range(1, a_max + 1):
        for b in range(-a, a + 1):
            numerator = b*b + D
            if numerator % (4*a):
                continue
            c = numerator // (4*a)
            if a > c:
                continue
            if (abs(b) == a or a == c) and b < 0:
                continue
            content = gcd(gcd(ZZ(a), ZZ(b)), ZZ(c))
            primitive_D = D // (content*content)
            if primitive_D == 3:
                ans += QQ(1) / 3
            elif primitive_D == 4:
                ans += QQ(1) / 2
            else:
                ans += QQ(1)
    _H_CACHE5Z[D] = ans
    return ans


# %% Cell 2 — H_{m,5}, Lambda_{1,m,5}, F_{m,5}, and the principal twist
def H_m5Z(m, n):
    """H_{m,5}(n) = sum_{t == m (mod 5)} H(4n-t^2)."""
    m, n = ZZ(m) % M5Z, ZZ(n)
    if n < 0:
        return QQ(0)
    T = ZZ(4*n).isqrt()
    return sum((hurwitz_H5Z(4*n - t*t)
                for t in range(-T, T + 1) if (t - m) % M5Z == 0), QQ(0))

def lambda_ell5Z(ell, m, N):
    """Lambda_{ell,m,5}(N), with the two signs counted separately."""
    ell, m, N = ZZ(ell), ZZ(m) % M5Z, ZZ(N)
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
        multiplicity = int((t - m) % M5Z == 0) + int((t + m) % M5Z == 0)
        if multiplicity:
            ans += (QQ(1) / 2 if s == 0 else QQ(1)) * multiplicity * d**ell
    return ans

def F_m5Z(m, n):
    """Holomorphic q^n coefficient of F_{m,5} before twisting."""
    m, n = ZZ(m) % M5Z, ZZ(n)
    if n < 0:
        return QQ(0)
    return H_m5Z(m, n) + QQ(1) / 2 * lambda_ell5Z(1, m, 4*n)

def chi0_10_5Z(n):
    """Principal character modulo 10, extended by zero at n=0."""
    n = ZZ(n)
    return 1 if n > 0 and gcd(n, 10) == 1 else 0

F_RAW5Z = {m: [F_m5Z(m, n) for n in range(NPREC5Z + 1)] for m in MS5Z}
F_TWIST5Z = {
    m: [QQ(chi0_10_5Z(n)) * F_RAW5Z[m][n]
        for n in range(NPREC5Z + 1)]
    for m in MS5Z
}

for m in MS5Z:
    print("F_{%s,5} first coefficients:" % m, F_RAW5Z[m][:12])
    print("F_{%s,5} twisted first coefficients:" % m, F_TWIST5Z[m][:12])


# %% Cell 3 — weight-2 Eisenstein basis, with E_2 tensor chi_{0,10} included
DIRICHLET5Z = DirichletGroup(M5Z, QQ)
EVEN_CHARS5Z = [chi for chi in DIRICHLET5Z if chi(-1) == 1]
print("Even characters modulo 5:", EVEN_CHARS5Z)

def E2_twist_column5Z():
    """q-expansion of E_2 tensor chi_{0,10}; its constant term is killed."""
    col = [QQ(0)]
    for n in range(1, NPREC5Z + 1):
        if gcd(ZZ(n), ZZ(10)) == 1:
            col.append(QQ(-24) * sum(divisors(n)))
        else:
            col.append(QQ(0))
    return col

E2_TWIST5Z = E2_twist_column5Z()
EIS_COLUMNS5Z = []
EIS_LABELS5Z = []
MFORM_SPACES5Z = []

for ci, chi in enumerate(EVEN_CHARS5Z):
    eps = chi.extend(LEVEL5Z)
    space = ModularForms(eps, WEIGHT5Z)
    MFORM_SPACES5Z.append(space)
    eis_forms = space.eisenstein_submodule().basis()
    print("character %s: dim M_2 = %s, Eisenstein dimension = %s" %
          (ci, space.dimension(), len(eis_forms)))
    qcols = [[QQ(eis.q_expansion(NPREC5Z + 1)[n])
              for n in range(NPREC5Z + 1)] for eis in eis_forms]

    if chi.is_trivial():
        # Put E_2 tensor chi_{0,10} first, then complete it to a QQ-basis
        # using Sage's rational Eisenstein basis.
        candidates = [("E2_twist", None, E2_TWIST5Z)] + [
            ("eis", j, col) for j, col in enumerate(qcols)]
        selected = []
        selected_specs = []
        current_rank = 0
        for kind, source_index, col in candidates:
            trial = selected + [col[:STURM5Z + 1]]
            trial_rank = matrix(QQ, trial).rank()
            if trial_rank > current_rank:
                selected.append(col[:STURM5Z + 1])
                selected_specs.append((kind, source_index, col))
                current_rank = trial_rank
        assert len(selected_specs) == len(eis_forms)
        for kind, source_index, col in selected_specs:
            if kind == "E2_twist":
                EIS_COLUMNS5Z.append(col)
                EIS_LABELS5Z.append({"kind": "E2_twist", "character": ci})
            else:
                EIS_COLUMNS5Z.append(col)
                EIS_LABELS5Z.append({"kind": "eis", "character": ci,
                                     "index": source_index})
    else:
        EIS_COLUMNS5Z.extend(qcols)
        EIS_LABELS5Z.extend([{"kind": "eis", "character": ci, "index": j}
                             for j in range(len(qcols))])


# %% Cell 4 — rational trace basis of all old/new cusp forms at level 100
def target_char_value5Z(tag, n):
    if tag == "principal":
        return 1
    r = ZZ(n) % 5
    if r == 0:
        return 0
    return 1 if r in (1, 4) else -1

def newforms_for_char5Z(level, tag):
    level = ZZ(level)
    wanted_conductor = ZZ(1) if tag == "principal" else ZZ(5)
    answer = []
    for orbit, f in enumerate(Newforms(Gamma1(level), WEIGHT5Z, names='z'), 1):
        eps = f.character()
        if ZZ(eps.conductor()) != wanted_conductor:
            continue
        units = [u for u in range(1, level + 1) if gcd(ZZ(u), level) == 1]
        if all(eps(u) == target_char_value5Z(tag, u) for u in units):
            answer.append((orbit, f))
    return answer

CUSP_COLUMNS5Z = []
CUSP_LABELS5Z = []
NEWFORM_INFO5Z = {}

for ci, chi in enumerate(EVEN_CHARS5Z):
    tag = "principal" if chi.is_trivial() else "quadratic"
    for level in divisors(LEVEL5Z):
        level = ZZ(level)
        for orbit, f in newforms_for_char5Z(level, tag):
            K = f.hecke_eigenvalue_field()
            NEWFORM_INFO5Z[(tag, level, ZZ(orbit))] = (f, K)
            print("newform: character=%s, level=%s, orbit=%s, field=%s" %
                  (tag, level, orbit, K))
            print("  first terms:", f.q_expansion(7))
            alphas = ([QQ(1)] if K == QQ else
                      [K.gen()**j for j in range(K.degree())])
            qf = f.q_expansion(NPREC5Z + 1)
            for degeneracy in divisors(LEVEL5Z // level):
                degeneracy = ZZ(degeneracy)
                for alpha in alphas:
                    col = [QQ(0)] * (NPREC5Z + 1)
                    for n in range(1, NPREC5Z + 1):
                        if n % degeneracy:
                            continue
                        coeff = K(qf[n // degeneracy])
                        value = K(alpha) * coeff
                        col[n] = QQ(value) if K == QQ else QQ(value.trace())
                    CUSP_COLUMNS5Z.append(col)
                    CUSP_LABELS5Z.append({"kind": "cusp", "character": tag,
                                          "level": level, "orbit": ZZ(orbit),
                                          "field": K, "alpha": K(alpha),
                                          "V": degeneracy})


# %% Cell 5 — exact Sturm-bound decomposition of the twisted forms
COLUMNS5Z = EIS_COLUMNS5Z + CUSP_COLUMNS5Z
LABELS5Z = EIS_LABELS5Z + CUSP_LABELS5Z
BASIS_MATRIX5Z = matrix(QQ, COLUMNS5Z).transpose()
EXPECTED_DIM5Z = sum(space.dimension() for space in MFORM_SPACES5Z)

print("Combined modular basis columns:", len(COLUMNS5Z),
      "expected:", EXPECTED_DIM5Z,
      "rank:", BASIS_MATRIX5Z.rank())
assert len(COLUMNS5Z) == EXPECTED_DIM5Z
assert BASIS_MATRIX5Z.rank() == EXPECTED_DIM5Z

SOLVE_MATRIX5Z = BASIS_MATRIX5Z.matrix_from_rows(list(range(STURM5Z + 1)))
SOLUTIONS5Z = {}

def decompose_twisted_F5Z(m):
    target = vector(QQ, F_TWIST5Z[m])
    sol = SOLVE_MATRIX5Z.solve_right(
        vector(QQ, F_TWIST5Z[m][:STURM5Z + 1]))
    reconstructed = BASIS_MATRIX5Z * sol
    bad = [n for n in range(NPREC5Z + 1) if reconstructed[n] != target[n]]
    print("\n===== m = %s =====" % m)
    print("Twisted F_{%s,5} matches through q^%s:" % (m, NPREC5Z), not bad)
    if bad:
        print("First mismatches:", bad[:10])
    assert not bad
    SOLUTIONS5Z[m] = sol

    for coefficient, label in zip(sol, LABELS5Z):
        if coefficient and label["kind"] != "cusp":
            if label["kind"] == "E2_twist":
                print("E_2 tensor chi_{0,10} coefficient:", coefficient)
            else:
                print("Eisenstein component character %s, basis index %s: %s" %
                      (label["character"], label["index"], coefficient))

    combined = {}
    for coefficient, label in zip(sol, LABELS5Z):
        if coefficient == 0 or label["kind"] != "cusp":
            continue
        key = (label["character"], label["level"], label["orbit"], label["V"])
        K = label["field"]
        combined[key] = combined.get(key, K(0)) + K(coefficient) * label["alpha"]

    print("Cusp-form terms:")
    if not combined:
        print("  0")
    for key in sorted(combined, key=lambda x: (x[0], x[1], x[2], x[3])):
        tag, level, orbit, degeneracy = key
        alpha = combined[key]
        if alpha == 0:
            continue
        f, K = NEWFORM_INFO5Z[(tag, level, orbit)]
        print("  orbit (%s, level %s, orbit %s), V_%s; coefficient = %s" %
              (tag, level, orbit, degeneracy, alpha))
        print("    newform begins:", f.q_expansion(6))
    return sol

for m in MS5Z:
    decompose_twisted_F5Z(m)


# %% Cell 6 — prime-class data and the special primes 2 and 5
def prime_eisenstein_and_cusp5Z(m, p):
    sol = SOLUTIONS5Z[m]
    eis = QQ(0)
    cusp = QQ(0)
    for j, (coefficient, label) in enumerate(zip(sol, LABELS5Z)):
        if label["kind"] == "cusp":
            cusp += coefficient * BASIS_MATRIX5Z[p, j]
        else:
            eis += coefficient * BASIS_MATRIX5Z[p, j]
    return eis, cusp

print("\nPrime data for p not dividing 10:")
for m in MS5Z:
    for r in [1, 2, 3, 4]:
        primes = [p for p in prime_range(3, 80)
                  if p not in (2, 5) and p % 5 == r]
        rows = []
        for p in primes:
            eis, cusp = prime_eisenstein_and_cusp5Z(m, p)
            rows.append((p, eis / (p + 1), cusp))
        print("m=%s, p mod 5=%s: (p, Eisenstein/(p+1), cusp) = %s" %
              (m, r, rows))

print("\nSpecial-prime table; direct class-number sums:")
print("p | m=0 | m=1 | m=2 | m=3 | m=4")
for p in [2, 5]:
    print(p, [H_m5Z(m, p) for m in range(5)])
    print("  F_m(p) and Lambda_1(4p)/2:")
    for m in range(5):
        print("  m=%s: F=%s, Lambda/2=%s, H=%s" %
              (m, F_m5Z(m, p),
               lambda_ell5Z(1, m, 4*p) / 2,
               H_m5Z(m, p)))

print("\nFor p not dividing 10, the divisor correction is:")
for r in [1, 2, 3, 4]:
    p = next(p for p in prime_range(3, 80) if p not in (2, 5) and p % 5 == r)
    print("p mod 5 = %s: Lambda_1(4p)/2 by m=0,...,4 = %s" %
          (r, [lambda_ell5Z(1, m, 4*p) / 2 for m in range(5)]))

