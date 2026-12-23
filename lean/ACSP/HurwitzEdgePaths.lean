import ACSP.HurwitzUnitEdges
import Mathlib.GroupTheory.Perm.Basic

/-! # Edge paths modulo backtracking and crossing a triangle -/
namespace ACSP.Hurwitz.Complex
noncomputable section
variable {V : Type} {E : V → V → Prop} {p q r z : V}

inductive EdgePath (E : V → V → Prop) : V → V → Type where
  | nil (x) : EdgePath E x x
  | step {x y z} : E x y → EdgePath E y z → EdgePath E x z

inductive Deform (E : V → V → Prop) : {p z : V} → EdgePath E p z → EdgePath E p z → Prop where
  | refl {p z : V} (a : EdgePath E p z) : Deform E a a
  | symm {p z : V} {a b : EdgePath E p z} : Deform E a b → Deform E b a
  | trans {p z : V} {a b c : EdgePath E p z} : Deform E a b → Deform E b c → Deform E a c
  | step {p q z : V} (h : E p q) {a b : EdgePath E q z} :
      Deform E a b → Deform E (.step h a) (.step h b)
  | cancel {p q z : V} (h : E p q) (g : E q p) (a : EdgePath E p z) :
      Deform E (.step h (.step g a)) a
  | triangle {p q r z : V} (h : E p q) (g : E q r) (l : E p r) (a : EdgePath E r z) :
      Deform E (.step h (.step g a)) (.step l a)

def homotopy (E : V → V → Prop) (p z : V) : Setoid (EdgePath E p z) where
  r := Deform E
  iseqv := ⟨Deform.refl, Deform.symm, Deform.trans⟩

abbrev Paths (E : V → V → Prop) (p z : V) := Quotient (homotopy E p z)

def pathClass (a : EdgePath E p z) : Paths E p z := Quotient.mk _ a

def prepend (h : E p q) : Paths E q z → Paths E p z :=
  Quotient.map (EdgePath.step h) (fun _ _ d => Deform.step h d)

theorem prepend_cancel (h : E p q) (g : E q p) (a : Paths E p z) :
    prepend h (prepend g a) = a := by
  induction a using Quotient.inductionOn with
  | _ b => exact Quotient.sound (Deform.cancel h g b)

theorem prepend_triangle (h : E p q) (g : E q r) (l : E p r) (a : Paths E r z) :
    prepend h (prepend g a) = prepend l a := by
  induction a using Quotient.inductionOn with
  | _ b => exact Quotient.sound (Deform.triangle h g l b)

def crossEdge (h : E p q) (g : E q p) : Paths E q z ≃ Paths E p z where
  toFun := prepend h
  invFun := prepend g
  left_inv := prepend_cancel g h
  right_inv := prepend_cancel h g

theorem path_exists (con : Connected E) (rev : ∀ {p q}, E p q → E q p)
    (p z : V) : Nonempty (EdgePath E p z) := by
  refine con (fun t => Nonempty (EdgePath E t z)) ?_ z p ⟨.nil _⟩
  rintro x y h ⟨a⟩
  exact ⟨.step (rev h) a⟩

theorem fiber_equiv (con : Connected E) (rev : ∀ {p q}, E p q → E q p)
    (z p : V) : Nonempty (Paths E p z ≃ Paths E z z) := by
  refine con (fun t => Nonempty (Paths E t z ≃ Paths E z z)) ?_ z p ⟨Equiv.refl _⟩
  rintro x y h ⟨e⟩
  exact ⟨(crossEdge h (rev h)).trans e⟩

end
end ACSP.Hurwitz.Complex
