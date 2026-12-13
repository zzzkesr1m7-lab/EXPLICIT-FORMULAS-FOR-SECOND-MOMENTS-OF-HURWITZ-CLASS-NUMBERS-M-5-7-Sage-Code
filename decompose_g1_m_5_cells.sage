# M=5 newform decomposition, split into Sage Notebook cells.
# Run cells from top to bottom in the same Sage kernel. Cell 2 defines g_coefficient, used by Cell 8.

# %% Cell 1 — imports, parameters, and Hurwitz class numbers
from sage.all import *
M = ZZ(5)
N = ZZ(25)
WEIGHT = ZZ(4)

def hurwitz_H(D):
    """Hurwitz class number H(D), with H(0)=-1/12."""
    D = ZZ(D)
    if D == 0:
        return QQ(-1) / 12
    if D < 0 or D % 4 not in (0, 3):
        return QQ(0)

    # Enumerate reduced positive definite forms [a,b,c] of discriminant -D.
    # The weight is 1/|Aut(Q)|, determined by the primitive discriminant.
    ans = QQ(0)
    a_max = ZZ(D // 3).isqrt()
    for a in range(1, a_max + 1):
        for b in range(-a, a + 1):
            numerator = b*b + D
            if numerator % (4*a) != 0:
                continue
            c = numerator // (4*a)
            if a > c:
                continue
            # Choose one representative on the reduced-form boundaries.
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
    return ans

# %% Cell 2 — class-number moments, g coefficients, and characters
def G1(m, M, n):
    """Sum (t^2-n)H(4n-t^2) over t == m (mod M)."""
    m, M, n = ZZ(m), ZZ(M), ZZ(n)
    if n < 0:
        return QQ(0)
    ans = QQ(0)
    bound = ZZ(4*n).isqrt()
    for t in range(-bound, bound + 1):
        if (t - m) % M == 0:
            ans += (t*t - n) * hurwitz_H(4*n - t*t)
    return ans


def lambda3(m, M, N):
    """Compute lambda_{3,m,M}(N), counting both signs separately.

    A pair (t,s) with t^2-s^2=N is represented by d=t-s, e=t+s.
    The starred s=0 terms receive weight 1/2.
    """
    m, M, N = ZZ(m), ZZ(M), ZZ(N)
    if N <= 0:
        return QQ(0)
    ans = QQ(0)
    for d in divisors(N):
        d = ZZ(d)
        e = N // d
        if d > e or (d + e) % 2 != 0:
            continue
        t = (d + e) // 2
        s = (e - d) // 2
        if not (0 <= s < t):
            continue
        multiplicity = int((t - m) % M == 0) + int((t + m) % M == 0)
        if multiplicity:
            ans += (QQ(multiplicity) / (2 if s == 0 else 1)) * d**3
    return ans

# Coefficients and characters used by every later cell.
def g_coefficient(m, n, M=5):
    """The q^n coefficient of g_{1,m,M}; g is cuspidal, so a_0=0."""
    m, n, M = ZZ(m), ZZ(n), ZZ(M)
    if n <= 0:
        return QQ(0)
    return 2*G1(m, M, n) + (QQ(1) / 4)*lambda3(m, M, 4*n)


def G_coefficient(n):
    """The q^n coefficient of G=(g_{1,1,5}-g_{1,2,5})/2."""
    return (QQ(1) / 2)*(g_coefficient(1, n, 5) - g_coefficient(2, n, 5))


def chi5_value(n):
    """The quadratic character (n/5), extended by zero on multiples of 5."""
    r = ZZ(n) % 5
    if r == 0:
        return 0
    return 1 if r in (1, 4) else -1


def chi0_10_value(n):
    """The relevant principal character modulo 10."""
    return 1 if gcd(ZZ(n), ZZ(10)) == 1 else 0


# ----------------------------------------------------------------------
# Newforms and rational trace forms
# ----------------------------------------------------------------------

# %% Cell 3 — character matching and trace coefficients
def target_character_value(tag, n):
    if tag == "principal":
        return 1
    if tag == "quadratic":
        return chi5_value(n)
    raise ValueError("Unknown character tag: %s" % tag)


def newforms_with_character(level, weight, tag):
    """Newform Galois orbits of exact level with the requested character."""
    level = ZZ(level)
    wanted_conductor = ZZ(1) if tag == "principal" else ZZ(5)
    answer = []
    all_orbits = Newforms(Gamma1(level), weight, names='a')
    for orbit_number, f in enumerate(all_orbits, 1):
        eps = f.character()
        if ZZ(eps.conductor()) != wanted_conductor:
            continue
        units = [n for n in range(1, level + 1) if gcd(ZZ(n), level) == 1]
        if not all(eps(n) == target_character_value(tag, n) for n in units):
            continue
        answer.append((orbit_number, f))
    return answer


def rational_trace(K, x):
    """Absolute field trace to QQ, returned as an exact rational."""
    if K == QQ:
        return QQ(x)
    return QQ(K(x).trace())


def coefficient_of_trace_oldform(f, K, alpha, degeneracy, n):
    """q^n coefficient of Tr_{K/Q}(alpha*f)|V_degeneracy."""
    n, degeneracy = ZZ(n), ZZ(degeneracy)
    if n <= 0 or n % degeneracy != 0:
        return QQ(0)
    return rational_trace(K, alpha * K(f.coefficient(n // degeneracy)))

# %% Cell 4 — build the oldform/newform trace basis
def rational_trace_basis(N, weight, tag):
    """Build the QQ trace basis including all oldform degeneracies at N."""
    labels = []
    data = []
    for level in divisors(N):
        level = ZZ(level)
        for orbit_number, f in newforms_with_character(level, weight, tag):
            K = f.hecke_eigenvalue_field()
            # Sage number fields are represented as simple extensions, so
            # powers of the defining generator give a Q-basis. NumberField
            # objects do not necessarily implement .basis().
            alphas = ([QQ(1)] if K == QQ else
                      [K.gen()**j for j in range(K.degree())])
            print("newform: level=%s, orbit=%s, field=%s, degree=%s" %
                  (level, orbit_number, K, K.degree()))
            print("  first terms:", f.q_expansion(7))
            for degeneracy in divisors(N // level):
                degeneracy = ZZ(degeneracy)
                for alpha in alphas:
                    label = "Tr_{K/Q}((%s)*f_{%s,%s})|V_%s" % (
                        alpha, level, orbit_number, degeneracy)
                    labels.append(label)
                    data.append((f, K, alpha, degeneracy))
    return labels, data


def target_coefficients(tag, bound):
    if tag == "principal":
        return vector(QQ, [g_coefficient(0, n, 5)
                           for n in range(1, bound + 1)])
    if tag == "quadratic":
        return vector(QQ, [G_coefficient(n)
                           for n in range(1, bound + 1)])
    raise ValueError("Unknown character tag: %s" % tag)


def expected_dimension(N, weight, tag):
    if tag == "principal":
        return CuspForms(Gamma0(N), weight).dimension()
    # This is the quadratic character modulo 25 induced from the Legendre
    # character modulo 5. Its conductor is 5 and its modulus is 25.
    D25 = DirichletGroup(N)
    chi = D25.gen(0)**10
    if ZZ(chi.conductor()) != 5:
        raise RuntimeError("The constructed character is not chi_5.")
    return CuspForms(chi, weight).dimension()

# %% Cell 5 — solve and certify one character component
def decompose_target(N, weight, tag):
    """Solve the exact Sturm-bound expansion in the rational trace basis."""
    N, weight = ZZ(N), ZZ(weight)
    index = Gamma0(N).index()
    bound = ZZ(weight*index // 12)
    expected = expected_dimension(N, weight, tag)
    labels, data = rational_trace_basis(N, weight, tag)

    all_columns = matrix(QQ, [
        [coefficient_of_trace_oldform(
            data[j][0], data[j][1], data[j][2], data[j][3], i + 1)
         for j in range(len(data))]
        for i in range(bound)
    ])

    # Keep an independent set of trace forms, in case Sage returns a redundant
    # Galois-orbit list for a particular version.
    independent = list(all_columns.transpose().pivots())
    A = all_columns.matrix_from_columns(independent)
    labels = [labels[j] for j in independent]
    target = target_coefficients(tag, bound)

    print("\nCharacter component:", tag)
    print("Level:", N, " weight:", weight)
    print("[SL2(Z):Gamma0(N)] =", index, " Sturm bound =", bound)
    print("Expected dimension:", expected)
    print("Trace-basis rank:", A.rank(), " independent forms:", A.ncols())

    if A.ncols() != expected:
        raise RuntimeError("Trace basis dimension mismatch: expected %s, got %s."
                           % (expected, A.ncols()))
    try:
        coordinates = A.solve_right(target)
    except ValueError:
        raise RuntimeError("The target did not lie in the proposed level-%s "
                           "newform/oldform trace span for %s character."
                           % (N, tag))
    if A * coordinates != target:
        raise RuntimeError("Exact Sturm-bound verification failed.")

    print("Target q-expansion through the Sturm bound:")
    print([(n, target[n - 1]) for n in range(1, bound + 1)
           if target[n - 1] != 0])
    print("Exact decomposition:")
    for j in range(len(labels)):
        if coordinates[j] != 0:
            print("  (%s) * %s" % (coordinates[j], labels[j]))
    print("Verified exactly through q^%s.\n" % bound)
    return labels, coordinates, data, bound

# %% Cell 6 — principal-character component
principal_result = decompose_target(N, WEIGHT, "principal")


# %% Cell 7 — quadratic-character component G=(g_1-g_2)/2
quadratic_result = decompose_target(N, WEIGHT, "quadratic")


# %% Cell 8 — prime coefficients after twisting by chi_{0,10}
def prime_coefficient_table(bound=50):
    """Print prime coefficients after the relevant principal-character twist."""
    print("Prime coefficients for p not dividing 10 (chi_{0,10}(p)=1):")
    for p in prime_range(3, bound + 1):
        if p in (2, 5):
            continue
        a0 = g_coefficient(0, p, 5)
        Gp = G_coefficient(p)
        print("p=%s, p mod 5=%s, chi_5(p)=%s, a_0(p)=%s, G(p)=%s" %
              (p, p % 5, chi5_value(p), a0, Gp))
prime_coefficient_table(50)

