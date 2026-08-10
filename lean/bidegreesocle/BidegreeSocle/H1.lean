/-
  BidegreeSocle.H1 — H^1(V4; F2) = Hom(V4, F2) = F2^2:
  every additive map from the Klein four-group (Bool x Bool with XOR) to F2
  is the linear form of its values on the two generators.

  (The same classification pattern as the companion degree-three release.)

  Core Lean 4 only.
-/
import BidegreeSocle.Socle

namespace BidegreeSocle

abbrev G := Bool × Bool

def gadd (x y : G) : G := (xor x.1 y.1, xor x.2 y.2)

def IsHom (f : G → Bool) : Prop :=
  ∀ x y : G, f (gadd x y) = xor (f x) (f y)

def linForm (c1 c2 : Bool) (g : G) : Bool :=
  xor (c1 && g.1) (c2 && g.2)

instance decForallG {p : G → Prop} [DecidablePred p] : Decidable (∀ x : G, p x) :=
  decidable_of_iff
      (p (false, false) ∧ p (false, true) ∧ p (true, false) ∧ p (true, true))
    ⟨fun ⟨h1, h2, h3, h4⟩ x =>
       match x with
       | (false, false) => h1
       | (false, true)  => h2
       | (true, false)  => h3
       | (true, true)   => h4,
     fun h => ⟨h _, h _, h _, h _⟩⟩

theorem linForm_isHom : ∀ c1 c2 : Bool, IsHom (linForm c1 c2) := by
  intro c1 c2 x y
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      cases c1 <;> cases c2 <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Classification: a homomorphism is determined by its values on the two
    generators (1,0) and (0,1); hence Hom(V4, F2) ≅ F2^2. -/
theorem hom_classify (f : G → Bool) (h : IsHom f) :
    ∀ g : G, f g = linForm (f (true, false)) (f (false, true)) g := by
  have h0 : f (false, false) = false := by
    have h1 : f (false, false) = xor (f (false, false)) (f (false, false)) :=
      h (false, false) (false, false)
    cases hval : f (false, false)
    · rfl
    · rw [hval] at h1
      exact absurd h1 (by decide)
  have hC : f (true, true) = xor (f (true, false)) (f (false, true)) :=
    h (true, false) (false, true)
  intro g
  cases g with
  | mk a b =>
    cases a <;> cases b
    · calc f (false, false) = false := h0
        _ = linForm (f (true, false)) (f (false, true)) (false, false) := by
              cases f (true, false) <;> cases f (false, true) <;> rfl
    · calc f (false, true) = f (false, true) := rfl
        _ = linForm (f (true, false)) (f (false, true)) (false, true) := by
              cases f (true, false) <;> cases f (false, true) <;> rfl
    · calc f (true, false) = f (true, false) := rfl
        _ = linForm (f (true, false)) (f (false, true)) (true, false) := by
              cases f (true, false) <;> cases f (false, true) <;> rfl
    · calc f (true, true) = xor (f (true, false)) (f (false, true)) := hC
        _ = linForm (f (true, false)) (f (false, true)) (true, true) := by
              cases f (true, false) <;> cases f (false, true) <;> rfl

end BidegreeSocle
