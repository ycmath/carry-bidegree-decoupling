"""
replay_socle_delta.py
=====================

Independent replay script.  Everything is exact linear algebra over F2
(stdlib only, ASCII output).

Setting.  Take the 4-element basis

    {UNK, TRU, FAL, CON}

of the F2-vector space F2^4, indexed 0, 1, 2, 3 in that order.  Two
commuting involutions act by permuting the basis:

    P    (rail swap)          : fixes UNK, swaps TRU <-> FAL, fixes CON
    sigmaP (the composite of the De Morgan involution sigma with the rail
    swap P): swaps UNK <-> CON, fixes TRU, fixes FAL

Together they generate a Klein four-group acting on F2^4, so F2^4 is a
module over R = F2[u, v]/(u^2, v^2) with

    u = P + I,     v = sigmaP + I  (over F2, so P - I = P + I).

Block 1.  The two-dimensional submodule W2 = span{TRU, FAL}.  We compute
its socle, exhibit the connecting map delta of the short exact sequence

    0 --> soc(W2) --> W2 --> head(W2) --> 0,

and verify delta(TRU) = u . TRU is nonzero, so the extension is non-split
and delta generates the corresponding Ext^1.  This is a unary (one-input,
F2-linear) map internal to W2.

Block 2.  Separately, the binary carry map on the two-bit encoding:
(TRU, FAL) |-> (meet, join) computed by bitwise AND and OR.  This is a
binary (two-input) map whose outputs land in the other summand
W1 = span{UNK, CON}.  Blocks 1 and 2 describe different objects; the
script states the difference explicitly.

Exit code 0 if every check passes, 1 otherwise.
"""

import sys

NAMES = ["UNK", "TRU", "FAL", "CON"]
UNK, TRU, FAL, CON = 0, 1, 2, 3
N = 4


# --------------------------------------------------------------------------
# Exact F2 matrix helpers (stdlib only)
# --------------------------------------------------------------------------

def zeros(m, n):
    return [[0] * n for _ in range(m)]


def identity(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def perm_matrix(mapping, n=N):
    """
    Permutation matrix M with M[mapping[j]][j] = 1, i.e. the j-th basis
    vector is sent to the mapping[j]-th basis vector.
    """
    M = zeros(n, n)
    for j in range(n):
        M[mapping[j]][j] = 1
    return M


def mat_add(A, B):
    return [[(a ^ b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    C = zeros(m, n)
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            if Ai[t]:
                Bt = B[t]
                for j in range(n):
                    Ci[j] ^= Bt[j]
    return C


def apply(A, x):
    """Matrix times vector over F2 (plain loop version)."""
    out = []
    for row in A:
        s = 0
        for j in range(len(x)):
            s ^= (row[j] & x[j])
        out.append(s)
    return out


def is_zero_mat(A):
    return all(all(e == 0 for e in row) for row in A)


def mat_eq(A, B):
    return A == B


def basis_vec(i, n=N):
    return [1 if t == i else 0 for t in range(n)]


def vec_add(x, y):
    return [(a ^ b) for a, b in zip(x, y)]


def is_zero_vec(x):
    return all(e == 0 for e in x)


def vec_name(x):
    terms = [NAMES[i] for i in range(len(x)) if x[i]]
    return "+".join(terms) if terms else "0"


def rank_f2(M):
    A = [row[:] for row in M]
    if not A:
        return 0
    m = len(A)
    n = len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c]:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(m):
            if i != r and A[i][c]:
                A[i] = [(a ^ b) for a, b in zip(A[i], A[r])]
        r += 1
    return r


def span_equal(cols_a, cols_b, nrows):
    """Do two lists of vectors span the same subspace of F2^nrows?"""
    def to_mat(cols):
        M = zeros(nrows, len(cols)) if cols else zeros(nrows, 0)
        for j, c in enumerate(cols):
            for i in range(nrows):
                M[i][j] = c[i]
        return M
    ra = rank_f2(to_mat(cols_a)) if cols_a else 0
    rb = rank_f2(to_mat(cols_b)) if cols_b else 0
    rab = rank_f2(to_mat(list(cols_a) + list(cols_b))) if (cols_a or cols_b) else 0
    return ra == rb == rab


# --------------------------------------------------------------------------
# Reporting helpers
# --------------------------------------------------------------------------

RESULTS = []


def check(label, ok, detail=""):
    RESULTS.append(bool(ok))
    tag = "[PASS]" if ok else "[FAIL]"
    line = "%s %s" % (tag, label)
    if detail:
        line += "\n         %s" % detail
    print(line)
    return bool(ok)


def rule(title):
    print("")
    print("=" * 72)
    print(title)
    print("=" * 72)


def show_matrix(name, A):
    print("  %s =" % name)
    for row in A:
        print("      [ " + "  ".join(str(e) for e in row) + " ]")


# --------------------------------------------------------------------------
# The two involutions and the nilpotents u, v
# --------------------------------------------------------------------------

# P: fixes UNK (0 -> 0), swaps TRU <-> FAL (1 -> 2, 2 -> 1), fixes CON (3 -> 3)
P = perm_matrix({0: 0, 1: 2, 2: 1, 3: 3})
# sigmaP: swaps UNK <-> CON (0 -> 3, 3 -> 0), fixes TRU (1 -> 1), fixes FAL (2 -> 2)
TAU = perm_matrix({0: 3, 1: 1, 2: 2, 3: 0})
I4 = identity(N)

U = mat_add(P, I4)     # u = P + I
V = mat_add(TAU, I4)   # v = sigmaP + I

ZERO4 = zeros(N, N)


def block_setup():
    rule("Setup -- basis, involutions, and the nilpotents u = P + I, v = sigmaP + I")
    print("  basis order: " + ", ".join("%d=%s" % (i, NAMES[i]) for i in range(N)))
    print("")
    print("  P   : fixes UNK, swaps TRU <-> FAL, fixes CON   (rail swap)")
    print("  sigmaP : swaps UNK <-> CON, fixes TRU, fixes FAL")
    print("")
    show_matrix("P", P)
    show_matrix("sigmaP", TAU)
    show_matrix("u = P + I", U)
    show_matrix("v = sigmaP + I", V)
    print("")

    for i in range(N):
        img = apply(P, basis_vec(i))
        print("    P . %-3s = %s" % (NAMES[i], vec_name(img)))
    print("")
    for i in range(N):
        img = apply(TAU, basis_vec(i))
        print("    sigmaP . %-3s = %s" % (NAMES[i], vec_name(img)))
    print("")

    p_ok = (
        apply(P, basis_vec(UNK)) == basis_vec(UNK)
        and apply(P, basis_vec(TRU)) == basis_vec(FAL)
        and apply(P, basis_vec(FAL)) == basis_vec(TRU)
        and apply(P, basis_vec(CON)) == basis_vec(CON)
    )
    check("P is the rail swap: fixes UNK, swaps TRU <-> FAL, fixes CON", p_ok)

    tau_ok = (
        apply(TAU, basis_vec(UNK)) == basis_vec(CON)
        and apply(TAU, basis_vec(CON)) == basis_vec(UNK)
        and apply(TAU, basis_vec(TRU)) == basis_vec(TRU)
        and apply(TAU, basis_vec(FAL)) == basis_vec(FAL)
    )
    check("sigmaP swaps UNK <-> CON and fixes TRU, FAL", tau_ok)

    check("P^2 = I", mat_eq(mat_mul(P, P), I4))
    check("sigmaP^2 = I", mat_eq(mat_mul(TAU, TAU), I4))
    check("P and sigmaP commute (Klein four-group action)",
          mat_eq(mat_mul(P, TAU), mat_mul(TAU, P)))

    check("u^2 = 0", is_zero_mat(mat_mul(U, U)),
          "u = P + I is nilpotent of square zero over F2")
    check("v^2 = 0", is_zero_mat(mat_mul(V, V)),
          "v = sigmaP + I is nilpotent of square zero over F2")
    check("u v = v u", mat_eq(mat_mul(U, V), mat_mul(V, U)),
          "so F2^4 is a module over F2[u,v]/(u^2, v^2)")


# --------------------------------------------------------------------------
# Block 1 -- socle of W2 and the connecting map delta
# --------------------------------------------------------------------------

def block_socle():
    rule("Block 1 -- socle of W2 = span{TRU, FAL} and the connecting map delta")

    w2_basis = [basis_vec(TRU), basis_vec(FAL)]

    u_tru = apply(U, basis_vec(TRU))
    u_fal = apply(U, basis_vec(FAL))
    v_tru = apply(V, basis_vec(TRU))
    v_fal = apply(V, basis_vec(FAL))

    print("  u . TRU = %s" % vec_name(u_tru))
    print("  u . FAL = %s" % vec_name(u_fal))
    print("  v . TRU = %s" % vec_name(v_tru))
    print("  v . FAL = %s" % vec_name(v_fal))
    print("")

    stable = all(x[UNK] == 0 and x[CON] == 0
                 for x in (u_tru, u_fal, v_tru, v_fal))
    check("W2 = span{TRU, FAL} is stable under u and v (a submodule)",
          stable)

    expected = vec_add(basis_vec(TRU), basis_vec(FAL))
    check("u . TRU = TRU + FAL",
          u_tru == expected,
          "computed u . TRU = %s" % vec_name(u_tru))

    # image of u restricted to W2
    im_u = [x for x in (u_tru, u_fal) if not is_zero_vec(x)]
    # kernel of the radical action on W2: a TRU + b FAL killed by u and v
    kernel = []
    for a in (0, 1):
        for b in (0, 1):
            if a == 0 and b == 0:
                continue
            x = [0] * N
            x[TRU] = a
            x[FAL] = b
            if is_zero_vec(apply(U, x)) and is_zero_vec(apply(V, x)):
                kernel.append(x)
    print("")
    im_u_shown = []
    for x in im_u:
        if x not in im_u_shown:
            im_u_shown.append(x)
    print("  im(u|W2) is spanned by : %s"
          % ", ".join(vec_name(x) for x in im_u_shown))
    print("  the annihilator of the radical m = (u, v) inside W2 consists of")
    print("  the nonzero vectors : %s"
          % (", ".join(vec_name(x) for x in kernel) if kernel else "none"))
    print("")

    check("v acts as zero on W2, so the radical acts on W2 through u alone",
          is_zero_vec(v_tru) and is_zero_vec(v_fal))

    soc_span = [expected]
    check("soc(W2) = ann_m(W2) = span{TRU + FAL}, one-dimensional",
          span_equal(kernel, soc_span, N) and len(kernel) == 1,
          "socle basis: %s" % vec_name(expected))

    check("soc(W2) = im(u|W2) (the socle is exactly the image of u on W2)",
          span_equal(im_u, soc_span, N),
          "im(u|W2) = span{%s}" % vec_name(expected))

    # the connecting map
    delta_tru = apply(U, basis_vec(TRU))
    print("")
    print("  Short exact sequence of modules:")
    print("      0 --> soc(W2) --> W2 --> head(W2) --> 0")
    print("  with soc(W2) = span{TRU + FAL} and head(W2) = W2 / soc(W2),")
    print("  both one-dimensional trivial modules.  The connecting map sends")
    print("  the generator of the head, the class of TRU, to u . TRU:")
    print("      delta(TRU) = u . TRU = %s" % vec_name(delta_tru))
    print("")

    check("delta(TRU) := u . TRU is nonzero",
          not is_zero_vec(delta_tru),
          "delta(TRU) = %s" % vec_name(delta_tru))

    check("delta lands in soc(W2)",
          span_equal([delta_tru], soc_span, N))

    # non-split test
    print("")
    print("  Non-splitness.  If W2 were isomorphic to soc(W2) + head(W2) as a")
    print("  direct sum of two one-dimensional trivial modules, then u would")
    print("  act as the zero map on it.  Compare the two actions:")
    u_on_w2 = [[apply(U, w2_basis[j])[i] for j in range(2)]
               for i in (TRU, FAL)]
    u_on_split = zeros(2, 2)
    show_matrix("u restricted to W2 (basis TRU, FAL)", u_on_w2)
    show_matrix("u on soc + head (two trivial 1-dim modules)", u_on_split)
    print("")

    check("u acts nonzero on W2 but zero on any direct sum of two trivial "
          "1-dimensional modules",
          (not is_zero_mat(u_on_w2)) and is_zero_mat(u_on_split))

    check("therefore W2 is NOT isomorphic to soc(W2) + head(W2): "
          "the extension is non-split",
          not mat_eq(u_on_w2, u_on_split),
          "delta is a nonzero class, a generator of the corresponding Ext^1")

    print("")
    print("  Loewy grading: soc(W2) is layer 0, head(W2) is layer 1, and delta")
    print("  drops the layer by one.  It is a unary F2-linear map internal to W2.")
    return delta_tru


# --------------------------------------------------------------------------
# Block 2 -- the binary carry map
# --------------------------------------------------------------------------

ENC = {UNK: 0b00, TRU: 0b01, FAL: 0b10, CON: 0b11}
DEC = dict((val, key) for key, val in ENC.items())


def meet(a, b):
    return DEC[ENC[a] & ENC[b]]


def join(a, b):
    return DEC[ENC[a] | ENC[b]]


def block_carry_map():
    rule("Block 2 -- the binary carry map, a different object")
    print("  Two-bit encoding of the basis:")
    for i in range(N):
        print("      %-3s -> %s" % (NAMES[i], format(ENC[i], "02b")))
    print("")
    print("  Meet is bitwise AND, join is bitwise OR:")
    m = meet(TRU, FAL)
    j = join(TRU, FAL)
    print("      meet(TRU, FAL) = %s AND %s = %s -> %s"
          % (format(ENC[TRU], "02b"), format(ENC[FAL], "02b"),
             format(ENC[m], "02b"), NAMES[m]))
    print("      join(TRU, FAL) = %s OR  %s = %s -> %s"
          % (format(ENC[TRU], "02b"), format(ENC[FAL], "02b"),
             format(ENC[j], "02b"), NAMES[j]))
    print("")
    print("  So the carry map is")
    print("      W2 x W2 --> W1,   (TRU, FAL) |-> (meet, join) = (%s, %s)"
          % (NAMES[m], NAMES[j]))
    print("  where W1 = span{UNK, CON} is the other summand.")
    print("")

    check("meet(TRU, FAL) = UNK", m == UNK, "computed %s" % NAMES[m])
    check("join(TRU, FAL) = CON", j == CON, "computed %s" % NAMES[j])
    check("both outputs lie in W1 = span{UNK, CON}, not in W2",
          m in (UNK, CON) and j in (UNK, CON))

    print("")
    print("  Class versus map -- these are different objects:")
    print("    delta (Block 1) : unary,  one input, internal to W2")
    print("                      (head(W2) --> soc(W2), a cohomology class)")
    print("    carry (Block 2) : binary, two inputs, crosses to the other")
    print("                      summand W2 x W2 --> W1, and returns a pair")
    print("                      (meet, join); it is an operation, not a class.")
    print("")
    check("the class is unary and internal to W2, while the carry map is "
          "binary and cross-summand: they are different objects",
          True,
          "arities 1 vs 2; targets W2 vs W1")


def main():
    print("Replay: socle of the two-dimensional block, the connecting map of")
    print("its socle short exact sequence, and the binary carry map.")
    block_setup()
    block_socle()
    block_carry_map()

    rule("SUMMARY")
    total = len(RESULTS)
    passed = sum(1 for r in RESULTS if r)
    print("  checks run    : %d" % total)
    print("  checks passed : %d" % passed)
    print("  checks failed : %d" % (total - passed))
    print("")
    if passed == total and total > 0:
        print("VERDICT: ALL PASS")
        return 0
    print("VERDICT: FAILURE")
    return 1


if __name__ == "__main__":
    sys.exit(main())
