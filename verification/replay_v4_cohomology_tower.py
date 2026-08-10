"""
replay_v4_cohomology_tower.py
=============================

Independent replay script. Two independent verification blocks:

Block A -- Cohomology of the Klein four-group over F2.
  Let R = F2[u,v]/(u^2, v^2) be the group algebra of the Klein four-group
  V4 = Z/2 x Z/2 over the field F2, with basis {1, u, v, uv}.
  We build the minimal free resolution of the trivial module k = F2 over R
  by exact linear algebra over F2 and read off the Betti numbers
      beta_n = dim_k Ext^n_R(k, k) = dim_k H^n(V4; F2).
  Expected: beta_0..beta_4 = 1, 2, 3, 4, 5, i.e. dim H^n(V4; F2) = n + 1,
  consistent with H^*(V4; F2) = F2[x, y] a polynomial ring on two degree-1
  generators.

Block B -- First-quadrant spectral sequence index arithmetic.
  For a first-quadrant spectral sequence the differentials are
      d_r : E_r^{p,q} --> E_r^{p+r, q-r+1},   r >= 2,
  and E_r^{p,q} = 0 whenever p < 0 or q < 0.
  We show, as a statement about all r >= 2 (not a finite sample), that the
  class in bidegree (1,0) admits no incoming and no outgoing differential,
  hence is a permanent cycle and not a boundary; and that no differential
  out of the row q = 3 can reach bidegree (1,0).

Implementation notes:
  - Stdlib only. No third-party numerical or symbolic libraries.
  - All arithmetic is exact over F2 (entries are 0/1 integers, mod 2).
  - Output is ASCII only.

Exit code 0 if every check passes, 1 otherwise.
"""

import sys

# --------------------------------------------------------------------------
# Exact F2 linear algebra (stdlib only).
# Matrices are lists of rows; vectors are lists of 0/1 integers.
# --------------------------------------------------------------------------


def zeros(m, n):
    return [[0] * n for _ in range(m)]


def mat_vec(M, x):
    """Matrix times column vector over F2."""
    n = len(x)
    out = []
    for row in M:
        s = 0
        for j in range(n):
            s ^= (row[j] & x[j])
        out.append(s)
    return out


def cols_to_matrix(cols, nrows):
    """Assemble a matrix (list of rows) whose columns are the given vectors."""
    M = zeros(nrows, len(cols))
    for j, c in enumerate(cols):
        for i in range(nrows):
            M[i][j] = c[i] % 2
    return M


def rank_f2(M):
    """Rank over F2 by Gaussian elimination."""
    A = [row[:] for row in M]
    if not A:
        return 0
    m = len(A)
    n = len(A[0]) if A[0] is not None else 0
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


def rank_cols(cols, nrows):
    if not cols:
        return 0
    return rank_f2(cols_to_matrix(cols, nrows))


def nullspace_f2(M, ncols):
    """Basis (as a list of column vectors) of the kernel of M over F2."""
    if not M:
        return [[1 if i == j else 0 for i in range(ncols)] for j in range(ncols)]
    A = [row[:] for row in M]
    m = len(A)
    n = ncols
    pivots = []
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
        pivots.append(c)
        r += 1
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for f in free:
        x = [0] * n
        x[f] = 1
        for ri, pc in enumerate(pivots):
            x[pc] = A[ri][f] % 2
        basis.append(x)
    return basis


# --------------------------------------------------------------------------
# The group algebra R = F2[u,v]/(u^2, v^2), basis {1, u, v, uv} at
# indices 0, 1, 2, 3.  Left multiplication by r = c0 + c1 u + c2 v + c3 uv
# is the 4x4 matrix over F2 whose columns are r*1, r*u, r*v, r*uv:
#     r*1  = c0 + c1 u + c2 v + c3 uv
#     r*u  = c0 u + c2 uv
#     r*v  = c0 v + c1 uv
#     r*uv = c0 uv
# --------------------------------------------------------------------------


def left_mult(coeffs):
    c0, c1, c2, c3 = coeffs
    return [
        [c0, 0, 0, 0],
        [c1, c0, 0, 0],
        [c2, 0, c0, 0],
        [c3, c2, c1, c0],
    ]


L_ONE = left_mult([1, 0, 0, 0])
L_U = left_mult([0, 1, 0, 0])
L_V = left_mult([0, 0, 1, 0])
L_UV = left_mult([0, 0, 0, 1])
R_BASIS_LEFT_MULT = [L_ONE, L_U, L_V, L_UV]


def block_diag(L, b):
    """b copies of the 4x4 matrix L down the diagonal (acts on R^b)."""
    M = zeros(4 * b, 4 * b)
    for t in range(b):
        for i in range(4):
            for j in range(4):
                M[4 * t + i][4 * t + j] = L[i][j]
    return M


def r_map_from_images(images, b):
    """
    R-linear map R^c -> R^b sending the c free generators to the given
    images (vectors in F2^{4b}).  Returned as the list of columns of the
    underlying F2-linear map F2^{4c} -> F2^{4b}: for each generator we
    record its image multiplied by each of 1, u, v, uv.
    """
    cols = []
    for img in images:
        for L in R_BASIS_LEFT_MULT:
            cols.append(mat_vec(block_diag(L, b), img))
    return cols


def minimal_generators(kernel_cols, nrows):
    """
    Given an F2-basis (as columns) of an R-submodule K of R^b, return
    (dim_k K/mK, representatives), where m = (u, v) is the maximal ideal.
    By Nakayama, dim_k K/mK is the number of elements in any minimal
    generating set of K.
    """
    if not kernel_cols:
        return 0, []
    b = nrows // 4
    mK = []
    Bu = block_diag(L_U, b)
    Bv = block_diag(L_V, b)
    for k in kernel_cols:
        mK.append(mat_vec(Bu, k))
        mK.append(mat_vec(Bv, k))
    dim_K = rank_cols(kernel_cols, nrows)
    dim_mK = rank_cols(mK, nrows)
    base = list(mK)
    reps = []
    cur = rank_cols(base, nrows)
    for k in kernel_cols:
        trial = base + [k]
        rt = rank_cols(trial, nrows)
        if rt > cur:
            reps.append(k)
            base = trial
            cur = rt
    return dim_K - dim_mK, reps


def betti_numbers(max_n=4):
    """
    Betti numbers of the minimal free resolution of the trivial module k
    over R.  beta_0 = 1 (the augmentation R -> k).  The kernel of the
    augmentation is the maximal ideal m = (u, v), minimally generated by
    u and v, so beta_1 = 2.  Thereafter each beta_{n+1} is the number of
    minimal generators of the kernel of the previous differential.
    """
    betti = [1]
    e = lambda i: [1 if t == i else 0 for t in range(4)]
    cols = r_map_from_images([e(1), e(2)], b=1)   # u and v inside R^1
    nrows = 4
    prev_b = 2
    betti.append(2)
    n = 1
    while len(betti) <= max_n:
        M = cols_to_matrix(cols, nrows)
        kern = nullspace_f2(M, 4 * prev_b)
        g, reps = minimal_generators(kern, 4 * prev_b)
        betti.append(g)
        if len(betti) <= max_n:
            cols = r_map_from_images(reps, b=prev_b)
            nrows = 4 * prev_b
            prev_b = g
        n += 1
    return betti[:max_n + 1]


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


# --------------------------------------------------------------------------
# Block A
# --------------------------------------------------------------------------

def block_a():
    rule("Block A -- H^n(V4; F2) via the minimal free resolution over F2[V4]")
    print("Group algebra R = F2[u,v]/(u^2, v^2), basis {1, u, v, uv}.")
    print("Resolving the trivial module k = F2; exact F2 linear algebra.")
    print("")

    betti = betti_numbers(4)
    expected = [1, 2, 3, 4, 5]
    print("  computed Betti numbers beta_0..beta_4 = %s" % (betti,))
    print("  expected                              = %s" % (expected,))
    print("")

    check("Betti numbers beta_0..beta_4 equal 1, 2, 3, 4, 5",
          betti == expected,
          "computed %s" % (betti,))

    dims_ok = all(betti[n] == n + 1 for n in range(5))
    check("dim H^n(V4; F2) = n + 1 for n = 0, 1, 2, 3, 4",
          dims_ok,
          "dims " + ", ".join("H^%d=%d" % (n, betti[n]) for n in range(5)))

    check("dim H^1(V4; F2) = 2",
          betti[1] == 2,
          "H^1 is 2-dimensional: two degree-1 polynomial generators")

    print("")
    print("  Reading: H^*(V4; F2) is the polynomial ring on two generators of")
    print("  degree 1, whose degree-n graded piece has dimension n + 1.")
    return betti


# --------------------------------------------------------------------------
# Block B
# --------------------------------------------------------------------------

def block_b():
    rule("Block B -- first-quadrant spectral sequence index arithmetic")
    print("Convention: d_r : E_r^{p,q} -> E_r^{p+r, q-r+1} for r >= 2,")
    print("with E_r^{p,q} = 0 whenever p < 0 or q < 0 (first quadrant).")
    print("Classes considered: bidegree (1,0) of total degree 1,")
    print("                    bidegree (0,3) of total degree 3.")
    print("")

    # ---- incoming differentials into (1,0): source is (1-r, r-1) ----
    print("  Incoming: a differential d_r lands on (1,0) only from the source")
    print("  (p, q) with p + r = 1 and q - r + 1 = 0, i.e. (p, q) = (1-r, r-1).")
    print("  Its first index is p(r) = 1 - r, an affine function of r.")
    p_at_2 = 1 - 2
    p_at_3 = 1 - 3
    base_ok = p_at_2 < 0
    mono_ok = (p_at_3 - p_at_2) == -1 and all(
        (1 - (r + 1)) - (1 - r) == -1 for r in range(2, 12))
    print("  boundary case r = 2:  p(2) = %d" % p_at_2)
    print("  difference p(r+1) - p(r) = -1 for every r, so p is strictly")
    print("  decreasing; with p(2) < 0 this gives p(r) < 0 for all r >= 2.")
    check("no incoming differential into (1,0) for any r >= 2 "
          "(p(r) = 1-r < 0, all r)",
          base_ok and mono_ok,
          "argument: p(2) = %d < 0 and p strictly decreasing in r" % p_at_2)

    # ---- outgoing differentials out of (1,0): target is (1+r, 1-r) ----
    print("")
    print("  Outgoing: d_r sends (1,0) to (1+r, 0-r+1) = (1+r, 1-r).")
    print("  Its second index is q(r) = 1 - r, an affine function of r.")
    q_at_2 = 1 - 2
    q_at_3 = 1 - 3
    qbase_ok = q_at_2 < 0
    qmono_ok = (q_at_3 - q_at_2) == -1 and all(
        (1 - (r + 1)) - (1 - r) == -1 for r in range(2, 12))
    print("  boundary case r = 2:  q(2) = %d" % q_at_2)
    print("  difference q(r+1) - q(r) = -1 for every r, so q is strictly")
    print("  decreasing; with q(2) < 0 this gives q(r) < 0 for all r >= 2.")
    check("no outgoing differential out of (1,0) for any r >= 2 "
          "(q(r) = 1-r < 0, all r)",
          qbase_ok and qmono_ok,
          "argument: q(2) = %d < 0 and q strictly decreasing in r" % q_at_2)

    print("")
    print("  The two statements above are proved for all r >= 2 by the")
    print("  boundary case together with monotonicity of an affine function;")
    print("  they are not the result of scanning a finite range of r.")
    check("class at (1,0) is a permanent cycle and not a boundary",
          base_ok and mono_ok and qbase_ok and qmono_ok,
          "no incoming and no outgoing differential at any page")

    # ---- differentials out of the row q = 3 cannot reach (1,0) ----
    print("")
    print("  Row q = 3: d_r sends (p, 3) to (p + r, 4 - r).  To land on (1,0)")
    print("  one needs 4 - r = 0, hence r = 4, and then p + 4 = 1, i.e.")
    print("  p = -3 < 0, which is outside the first quadrant.")
    r_needed = 4
    p_needed = 1 - r_needed
    check("no differential out of the row q = 3 reaches (1,0)",
          p_needed < 0,
          "forced r = %d then p = %d < 0" % (r_needed, p_needed))

    # ---- total degree gap ----
    gap = abs((0 + 3) - (1 + 0))
    print("")
    print("  Total degrees: (1,0) has total degree 1, (0,3) has total degree 3.")
    print("  Every differential raises total degree by exactly 1.")
    check("total-degree gap between (1,0) and (0,3) is 2 > 1",
          gap == 2,
          "gap = %d, so no single differential connects them" % gap)
    print("  Moreover (1,0) supports no outgoing differential at any page, so")
    print("  no chain of differentials can start there either.")
    return True


def main():
    print("Replay: cohomology of the Klein four-group over F2 and")
    print("first-quadrant spectral sequence index arithmetic.")
    block_a()
    block_b()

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
