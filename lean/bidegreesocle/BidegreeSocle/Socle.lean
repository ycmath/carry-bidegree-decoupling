/-
  BidegreeSocle.Socle — the group algebra F2[V4] acting on the carrier module:
  u = P - 1, v = sigmaP - 1; nilpotency and commutation; the resolved block
  W2 = span{TRU, FAL}; socle, the connecting differential delta(TRU) = TRU+FAL,
  the nonsplitness witness, and the extension-cocycle values (the carry
  character chi_R).

  Vectors in the 4-dimensional F2 permutation module k[L] are represented as
  4-tuples of Booleans (coefficients of UNK, TRU, FAL, CON), with XOR addition.

  Core Lean 4 only.
-/

namespace BidegreeSocle

/-- A vector of the permutation module k[L]: coefficients of (UNK, TRU, FAL, CON). -/
structure V where
  cU : Bool
  cT : Bool
  cF : Bool
  cC : Bool
deriving DecidableEq

/-- Addition (characteristic 2). -/
def add (x y : V) : V := ⟨xor x.cU y.cU, xor x.cT y.cT, xor x.cF y.cF, xor x.cC y.cC⟩

def zero : V := ⟨false, false, false, false⟩

/-- Basis vectors. -/
def eU : V := ⟨true, false, false, false⟩
def eT : V := ⟨false, true, false, false⟩
def eF : V := ⟨false, false, true, false⟩
def eC : V := ⟨false, false, false, true⟩

/-- The rail swap P: swaps TRU and FAL, fixes UNK and CON. -/
def Pmap (x : V) : V := ⟨x.cU, x.cF, x.cT, x.cC⟩

/-- The De Morgan involution sigma: swaps UNK <-> CON and TRU <-> FAL. -/
def Smap (x : V) : V := ⟨x.cC, x.cF, x.cT, x.cU⟩

/-- The composite sigma∘P: swaps UNK <-> CON, fixes TRU and FAL. -/
def SPmap (x : V) : V := ⟨x.cC, x.cT, x.cF, x.cU⟩

/-- u = P - 1 = P + 1 (characteristic 2). -/
def u (x : V) : V := add (Pmap x) x

/-- v = sigmaP - 1 = sigmaP + 1. -/
def v (x : V) : V := add (SPmap x) x

/-! Decidability of finite quantifiers over V. -/

instance decForallV {p : V → Prop} [DecidablePred p] : Decidable (∀ x : V, p x) :=
  decidable_of_iff
      (∀ a b c d : Bool, p ⟨a, b, c, d⟩)
    ⟨fun h x => match x with | ⟨a, b, c, d⟩ => h a b c d,
     fun h a b c d => h ⟨a, b, c, d⟩⟩

instance decForallBool {p : Bool → Prop} [DecidablePred p] :
    Decidable (∀ b : Bool, p b) :=
  decidable_of_iff (p false ∧ p true)
    ⟨fun ⟨h0, h1⟩ b => by cases b <;> assumption,
     fun h => ⟨h false, h true⟩⟩

/-- sigma∘P computed as the composite of the two involutions. -/
theorem SPmap_eq : ∀ x : V, SPmap x = Smap (Pmap x) := by decide

/-- The generators are commuting involutions. -/
theorem Pmap_invol : ∀ x, Pmap (Pmap x) = x := by decide
theorem Smap_invol : ∀ x, Smap (Smap x) = x := by decide
theorem PS_comm : ∀ x, Pmap (Smap x) = Smap (Pmap x) := by decide

/-- Lemma 2.2 computational content: u^2 = 0, v^2 = 0, uv = vu. -/
theorem u_sq : ∀ x, u (u x) = zero := by decide
theorem v_sq : ∀ x, v (v x) = zero := by decide
theorem uv_comm : ∀ x, u (v x) = v (u x) := by decide

/-- Lemma 2.3: block actions. On W2 = {TRU, FAL}: v acts by zero, and
    u sends both basis vectors to TRU + FAL. On W1 = {UNK, CON}: u acts by
    zero, and v sends both basis vectors to UNK + CON. -/
theorem v_kills_W2 : v eT = zero ∧ v eF = zero := by decide
theorem u_on_W2 : u eT = add eT eF ∧ u eF = add eT eF := by decide
theorem u_kills_W1 : u eU = zero ∧ u eC = zero := by decide
theorem v_on_W1 : v eU = add eU eC ∧ v eC = add eU eC := by decide

/-- Proposition 4.1: the socle generator TRU + FAL is killed by both u and v,
    and delta(TRU) := u·TRU = TRU + FAL is nonzero. -/
theorem socle_killed : u (add eT eF) = zero ∧ v (add eT eF) = zero := by decide

theorem delta_TRU_nonzero : u eT = add eT eF ∧ add eT eF ≠ zero := by decide

/-- W2 vectors: cU = cC = false. -/
def inW2 (x : V) : Prop := x.cU = false ∧ x.cC = false

instance : DecidablePred inW2 := fun x => by unfold inW2; infer_instance

/-- The socle of W2 is exactly ⟨TRU+FAL⟩: a W2 vector killed by u is 0 or TRU+FAL. -/
theorem socle_char :
    ∀ x : V, inW2 x → u x = zero → (x = zero ∨ x = add eT eF) := by decide

/-- Nonsplitness witness (Theorem 4.2): u acts as zero on every vector fixed by
    P and sigmaP (i.e. on any sum of trivial modules), but u·TRU ≠ 0. Hence W2
    is not a direct sum of trivial modules. -/
theorem trivial_action_killed :
    ∀ x : V, Pmap x = x → u x = zero := by decide

theorem W2_not_trivial : ¬ (Pmap eT = eT) := by decide

/-- Theorem 4.2, the extension cocycle: with section s(head gen) = TRU and
    soc generator TRU + FAL, the cocycle values are
    c(P) = P·TRU + TRU = TRU+FAL  (value 1),
    c(sigma) = sigma·TRU + TRU = TRU+FAL  (value 1),
    c(sigmaP) = sigmaP·TRU + TRU = 0  (value 0).
    These are the values of the resolved-face character chi_R (the carry). -/
theorem cocycle_P : add (Pmap eT) eT = add eT eF := by decide
theorem cocycle_S : add (Smap eT) eT = add eT eF := by decide
theorem cocycle_SP : add (SPmap eT) eT = zero := by decide

end BidegreeSocle
