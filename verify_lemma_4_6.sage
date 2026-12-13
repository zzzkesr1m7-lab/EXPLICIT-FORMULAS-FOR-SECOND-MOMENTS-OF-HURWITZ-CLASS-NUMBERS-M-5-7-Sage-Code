# =============================================================================
# Verification of Lemma 4.6 (Twists for M = 5) via Sturm's bound through q^10
# =============================================================================
#
# This SageMath script verifies the six twist identities in Lemma 4.6:
#   Weight 4, trivial character (space S_4(Gamma_0(25), 1)):
#     (1)  f_{25,2}       = f_{25,1} \otimes \chi_5
#     (2)  f_{25,3}       = f_{5,1}  \otimes \chi_5
#   Weight 4, character \chi_5 (space S_4(Gamma_0(25), \chi_5)):
#     (3a) f_{25,4}       = f_{25,1} \otimes \overline{\rho}
#     (3b) f_{25,4}^\sigma = f_{25,1} \otimes \rho
#     (4a) f_{25,5}       = f_{5,1}  \otimes \overline{\rho}
#     (4b) f_{25,5}^\sigma = f_{5,1}  \otimes \rho
#
# By Hijikata-Pizer-Shemanske (Proposition 3.4), both sides of each identity
# lie in S_4(Gamma_0(25), \phi') with \phi' in {1, \chi_5}.
# Since [SL_2(Z) : Gamma_0(25)] = 30, the Sturm bound is
#     B_4(25) = (4 / 12) * 30 = 10,
# so agreement of q-expansions through q^10 (i.e., up to O(q^11)) implies exact
# equality of modular forms.
# =============================================================================

# 1. Compute and verify the Sturm bound for S_4(Gamma_0(25), phi')
k = 4
N = 25
B = Gamma0(N).sturm_bound(k)
assert B == ZZ(k * Gamma0(N).index() / 12) == 10
prec = B + 1  # O(q^11) covers all coefficients a_n for 0 <= n <= 10

print(f"[SL_2(Z) : Gamma_0({N})] = {Gamma0(N).index()}")
print(f"Sturm bound B_{k}({N}) = {B} (verifying coefficients through q^{B}, i.e., O(q^{prec}))\n")

# 2. Construct Dirichlet characters modulo 5 over K = Q(i)
K = CyclotomicField(4)
i = K.gen()
assert i**2 == -1

G5 = DirichletGroup(5, K)
rho = [c for c in G5 if c(2) == i][0]        # quartic character: rho(2) = i
rho_bar = rho**3                             # conjugate character: rho_bar(2) = -i
chi5 = rho**2                                # quadratic character: chi5(2) = -1

assert rho_bar(2) == -i
assert chi5(2) == -1
assert rho * chi5 == rho_bar

# Quadratic character chi_5 extended to modulus 25 over QQ to build S_4(Gamma_0(25), chi_5)
G25_Q = DirichletGroup(25, QQ)
chi5_25 = [c for c in G25_Q if c(2) == -1][0]
assert chi5_25.conductor() == 5 and chi5_25.order() == 2

# 3. Construct the newforms and identify each uniquely by its T_2 eigenvalue (or its square)
nf5 = Newforms(Gamma0(5), k)
f5_1 = nf5[0]
assert f5_1.q_expansion(prec)[2] == -4       # LMFDB 5.4.a.a

nf25_triv = Newforms(Gamma0(25), k)
by_a2_triv = {f.q_expansion(prec)[2]: f for f in nf25_triv}
f25_1 = by_a2_triv[-1]                       # LMFDB 25.4.a.a
f25_2 = by_a2_triv[1]                        # LMFDB 25.4.a.b
f25_3 = by_a2_triv[4]                        # LMFDB 25.4.a.c

nf25_chi5 = Newforms(chi5_25, k, names='beta')
by_a2sq_chi5 = {f.q_expansion(prec)[2]**2: f for f in nf25_chi5}
f25_4_orbit = by_a2sq_chi5[-1]               # LMFDB 25.4.b.b (beta_3^2 = -1)
f25_5_orbit = by_a2sq_chi5[-16]              # LMFDB 25.4.b.a (beta_4^2 = -16)

# 4. Helper functions in K[[q]] truncated at O(q^prec)
R = PowerSeriesRing(K, 'q', default_prec=prec)

def lift_qexp(f, prec):
    qe = f.q_expansion(prec)
    return R([K(qe[n]) for n in range(prec)]).add_bigoh(prec)

def twist_qexp(f, chi, prec):
    qe = f.q_expansion(prec)
    return R([K(qe[n]) * K(chi(n)) for n in range(prec)]).add_bigoh(prec)

def embed_qexp(f, target_a2, prec):
    qe = f.q_expansion(prec)
    L = qe.base_ring()
    embs = [e for e in L.embeddings(K) if e(qe[2]) == target_a2]
    assert len(embs) == 1
    emb = embs[0]
    return R([emb(qe[n]) for n in range(prec)]).add_bigoh(prec)

# Lift/embed all forms into K[[q]] / (q^11)
q_f5_1       = lift_qexp(f5_1, prec)
q_f25_1      = lift_qexp(f25_1, prec)
q_f25_2      = lift_qexp(f25_2, prec)
q_f25_3      = lift_qexp(f25_3, prec)

# Fix embeddings beta_3 = i (conjugate -i) and beta_4 = 4i (conjugate -4i)
q_f25_4      = embed_qexp(f25_4_orbit,  i,   prec)
q_f25_4_conj = embed_qexp(f25_4_orbit, -i,   prec)
q_f25_5      = embed_qexp(f25_5_orbit,  4*i, prec)
q_f25_5_conj = embed_qexp(f25_5_orbit, -4*i, prec)

# 5. Verify all six identities of Lemma 4.6 through q^10
checks = [
    ("(1)  f_{25,2}       == f_{25,1} x chi_5",   q_f25_2,      twist_qexp(f25_1, chi5,    prec)),
    ("(2)  f_{25,3}       == f_{5,1}  x chi_5",   q_f25_3,      twist_qexp(f5_1,  chi5,    prec)),
    ("(3a) f_{25,4}       == f_{25,1} x rho_bar", q_f25_4,      twist_qexp(f25_1, rho_bar, prec)),
    ("(3b) f_{25,4}^sigma == f_{25,1} x rho",     q_f25_4_conj, twist_qexp(f25_1, rho,     prec)),
    ("(4a) f_{25,5}       == f_{5,1}  x rho_bar", q_f25_5,      twist_qexp(f5_1,  rho_bar, prec)),
    ("(4b) f_{25,5}^sigma == f_{5,1}  x rho",     q_f25_5_conj, twist_qexp(f5_1,  rho,     prec)),
]

for label, lhs, rhs in checks:
    ok = (lhs == rhs)
    print(f"{label} : {'PASS' if ok else 'FAIL'}")
    print(f"    q-expansion: {lhs}")
    assert ok, f"Mismatch in {label}: {lhs} != {rhs}"

print("\nAll 6 twist identities in Lemma 4.6 verified through Sturm bound q^10!")
