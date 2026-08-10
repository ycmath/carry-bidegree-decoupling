/-
  BidegreeSocle.IndexNoGo — the index arithmetic of the bidegree decoupling
  (Lemmas 5.1 and 5.2), proved for ALL r ≥ 2 by integer arithmetic — not by
  finite enumeration.

  Conventions: a first-quadrant cohomological spectral sequence has
  differentials d_r : E^{p,q} → E^{p+r, q-r+1}, r ≥ 2, and E^{p,q} = 0
  whenever p < 0 or q < 0.

  Core Lean 4 only.
-/

namespace BidegreeSocle

/-- Lemma 5.1(1): for every r ≥ 2 the source (1-r, r-1) of a differential
    into position (1,0) has negative first coordinate. -/
theorem no_incoming (r : Int) (h : 2 ≤ r) : 1 - r < 0 := by omega

/-- Lemma 5.1(2): for every r ≥ 2 the target (1+r, 1-r) of a differential
    out of position (1,0) has negative second coordinate. -/
theorem no_outgoing (r : Int) (h : 2 ≤ r) : 1 - r < 0 := by omega

/-- Lemma 5.2 (total-degree bookkeeping): every d_r raises total degree by
    exactly one. -/
theorem dr_total_degree (p q r : Int) : (p + r) + (q - r + 1) = p + q + 1 := by
  omega

/-- Lemma 5.2(1): no single differential connects total degree 1 to total
    degree 3 (the gap is 2, a single step moves by 1). -/
theorem single_step_gap (p q : Int) (h : p + q = 1) (r : Int) :
    (p + r) + (q - r + 1) ≠ 3 := by omega

/-- Lemma 5.2(3): a differential leaving any position (p, 3) lands in total
    degree p + 4; reaching (1,0) would force r = 4 and p = -3 < 0. -/
theorem row3_lands_high (p r : Int) : (p + r) + (3 - r + 1) = p + 4 := by omega

theorem row3_cannot_reach_10 (p r : Int) (hp : 0 ≤ p) (h2 : 2 ≤ r)
    (htarget : p + r = 1 ∧ 3 - r + 1 = 0) : False := by
  obtain ⟨h1, h3⟩ := htarget
  omega

end BidegreeSocle
