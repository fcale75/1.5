import ACSP.HurwitzRankConsequences

/-!
# Change of coefficients on finite Weil functions

Applying a coefficient automorphism to an additive character
conjugates the whole finite action. This follows on the generators
from the two formulas, and passes to even functions.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


variable (D E : Formulas F k) (r : k ≃+* k)
    (rel : ∀ a, r (D.ψ a : k) = (E.ψ a : k))

def changeValues : Functions F k ≃+ Functions F k where
  toFun f x := r (f x)
  invFun f x := r.symm (f x)
  left_inv f := by ext; simp
  right_inv f := by ext; simp
  map_add' f h := by ext; simp

def compatible : Subgroup J₃ where
  carrier := {g | ∀ f, changeValues r (D.Ω g f) = E.Ω g (changeValues r f)}
  one_mem' := by intro f; rw [map_one,map_one]; rfl
  mul_mem' := by
    intro g h a b f
    rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,a _,b _]
  inv_mem' := by
    intro g a f
    apply (E.Ω g).injective
    rw [← a _,← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
      mul_inv_cancel,map_one,map_one]
    rfl

omit [CharP k 2] in
include rel in
theorem change_action (g : J₃) (f : Functions F k) :
    changeValues r (D.Ω g f) = E.Ω g (changeValues r f) := by
  have all : compatible D E r = ⊤ := by
    apply generate
    · intro B h u
      funext x
      change r (D.Ω (upper B h) u x) = _
      rw [D.shear,E.shear,map_mul,rel]
      rfl
    intro i u
    rw [D.fourier,E.fourier]
    funext x
    change r (partialFourier D.ψ i u x) = _
    simp only [partialFourier,Residue.fourier,smul_eq_mul,map_sum,map_mul,rel]
    rfl
  have mem : g ∈ compatible D E r := by rw [all]; trivial
  exact mem f

def changeEven : Y F k ≃+ Y F k where
  toFun f := ⟨changeValues r f.val,(even_iff _).mpr
    (fun x => congrArg r ((even_iff _).mp f.property x))⟩
  invFun f := ⟨changeValues r.symm f.val,(even_iff _).mpr
    (fun x => congrArg r.symm ((even_iff _).mp f.property x))⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact r.symm_apply_apply _
  right_inv f := by
    apply Subtype.ext
    funext x
    exact r.apply_symm_apply _
  map_add' f h := Subtype.ext (map_add (changeValues r) f.val h.val)

omit [Fintype F] in
theorem change_scale (a : k) (f : Y F k) :
    changeEven r (a • f) = r a • changeEven r f :=
  Subtype.ext (funext fun x => map_mul r a (f.val x))

include rel in
theorem change_even_action (C : CentralQuotient F G) (g : G) (f : Y F k) :
    changeEven r (evenAction C D g f) = evenAction C E g (changeEven r f) := by
  obtain ⟨a,rfl⟩ := C.onto g
  apply Subtype.ext
  change changeValues r (evenAction C D (C.π a) f).val = _
  rw [even_apply,even_apply]
  exact change_action D E r rel a f.val


end
end ACSP.Hurwitz.FiniteModel
