import Mathlib.Algebra.Quaternion
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Hurwitz order in the rational Hamilton algebra

The four coordinates are the coefficients of 1,i,j,σ, in that order.
In particular the last coordinate is twice the k component.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

abbrev Q := ℍ[ℚ]
scoped instance quaternionEq : DecidableEq Q := (Quaternion.equivProd ℚ).injective.decidableEq

def i : Q := ⟨0,1,0,0⟩
def j : Q := ⟨0,0,1,0⟩
def k : Q := ⟨0,0,0,1⟩
def σ : Q := ⟨1/2,1/2,1/2,1/2⟩

def coord (a b c d : ℤ) : Q := ⟨a + (d:ℚ)/2,b + (d:ℚ)/2,c + (d:ℚ)/2,(d:ℚ)/2⟩

theorem coord_zero {a b c d : ℤ} (h : coord a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha : (a:ℚ) + (d:ℚ)/2 = 0 := congrArg QuaternionAlgebra.re h
  have hb : (b:ℚ) + (d:ℚ)/2 = 0 := congrArg QuaternionAlgebra.imI h
  have hc : (c:ℚ) + (d:ℚ)/2 = 0 := congrArg QuaternionAlgebra.imJ h
  have hd : (d:ℚ)/2 = 0 := congrArg QuaternionAlgebra.imK h
  rw [hd,add_zero] at ha hb hc
  have hd' : (d:ℚ) = 0 := by linarith
  exact_mod_cast And.intro ha (And.intro hb (And.intro hc hd'))

theorem coord_mul (a b c d e f g l : ℤ) :
    coord a b c d * coord e f g l =
    coord (a*e-b*f-c*g-b*g+c*f-b*l-d*g-d*l)
      (a*f+b*e-b*g+c*f+c*l+d*f-d*g)
      (a*g+c*e-b*g+c*f-b*l+c*l+d*f)
      (a*l+d*e+2*b*g-2*c*f+b*l-c*l-d*f+d*g+d*l) := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      coord,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] <;> ring

def order : Subring Q where
  carrier := {q | ∃ a b c d, coord a b c d = q}
  one_mem' := ⟨1,0,0,0,by decide +kernel⟩
  zero_mem' := ⟨0,0,0,0,by decide +kernel⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,l,rfl⟩
    exact ⟨_,_,_,_,(coord_mul a b c d e f g l).symm⟩
  add_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,l,rfl⟩
    refine ⟨a+e,b+f,c+g,d+l,?_⟩
    apply Quaternion.ext <;> simp [coord] <;> ring
  neg_mem' := by
    rintro _ ⟨a,b,c,d,rfl⟩
    refine ⟨-a,-b,-c,-d,?_⟩
    apply Quaternion.ext <;> simp [coord] <;> ring

theorem conjugate_integral {q : Q} (h : q ∈ order) : star q ∈ order := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  refine ⟨a+d,-b,-c,-d,?_⟩
  apply Quaternion.ext <;> simp [coord] <;> ring

def test (q : Q) : Bool :=
  decide (coord (q.re-q.imK).num (q.imI-q.imK).num (q.imJ-q.imK).num (2*q.imK).num = q)

theorem integral_of_test {q : Q} (h : test q = true) : q ∈ order :=
  ⟨_,_,_,_,of_decide_eq_true h⟩

end
end ACSP.Hurwitz.Arithmetic
