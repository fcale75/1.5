import ACSP.HurwitzSignSquare

/-!
# Constructing the other models from one finite Weil action

Transport the action by applying a field automorphism pointwise.
For finite fields of orders three and five the first Frobenius
changes the square class. At five the second Frobenius gives
the inverse additive character.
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


variable (r : k ≃+* k)

omit [Field F] [Fintype F] [CharP k 2] in
theorem values_smul (a : k) (f : Functions F k) :
    changeValues r (a • f) = r a • changeValues r f :=
  funext fun x => map_mul r a (f x)

def transport (e : Functions F k ≃ₗ[k] Functions F k) :
    Functions F k ≃ₗ[k] Functions F k where
  toFun f := changeValues r (e (changeValues r.symm f))
  invFun f := changeValues r (e.symm (changeValues r.symm f))
  map_add' f h := by simp only [map_add]
  map_smul' a f := by
    rw [values_smul,map_smul,values_smul,r.apply_symm_apply]
    rfl
  left_inv f := by
    change changeValues r (e.symm ((changeValues r).symm (changeValues r
      (e ((changeValues r).symm f))))) = f
    rw [AddEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,AddEquiv.apply_symm_apply]
  right_inv f := by
    change changeValues r (e ((changeValues r).symm (changeValues r
      (e.symm ((changeValues r).symm f))))) = f
    rw [AddEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

variable (D : Formulas F k)

def transported : J₃ →* Functions F k ≃ₗ[k] Functions F k where
  toFun g := transport r (D.Ω g)
  map_one' := by
    rw [map_one]
    exact LinearEquiv.ext (fun f => (changeValues r).apply_symm_apply f)
  map_mul' g h := by
    rw [map_mul]
    apply LinearEquiv.ext
    intro f
    change changeValues r (D.Ω g (D.Ω h (changeValues r.symm f))) =
      changeValues r (D.Ω g ((changeValues r).symm (changeValues r (D.Ω h (changeValues r.symm f)))))
    rw [AddEquiv.symm_apply_apply]

def translate : Formulas F k where
  ψ a := Units.map r.toMonoidHom (D.ψ a)
  add a b := by rw [D.add,map_mul]
  nt := by
    obtain ⟨a,h⟩ := D.nt
    refine ⟨a,fun e => h (Units.ext (r.injective ?_))⟩
    rw [Units.val_one,map_one]
    exact congrArg Units.val e
  Ω := transported r D
  shear B h f x := by
    change r (D.Ω (upper B h) (changeValues r.symm f) x) = _
    rw [D.shear,map_mul]
    exact congrArg (r (D.ψ (quadratic B x) : k) * ·) (r.apply_symm_apply (f x))
  fourier i f := by
    funext x
    change r (D.Ω (exchange F i) (changeValues r.symm f) x) = _
    rw [D.fourier]
    simp only [partialFourier,Residue.fourier,smul_eq_mul,map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (r (D.ψ (-(x i*t)) : k) * ·)
      (r.apply_symm_apply (f (Function.update x i t)))

variable [PerfectRing k 2]

def other := translate (frobeniusEquiv k 2) D

theorem conjugate_other : Conjugate D (other D) := fun _ => rfl

theorem opposite_five (D : Formulas (ZMod 5) k) (a : ZMod 5) :
    D.ψ a = (other (other D)).ψ (-a) := by
  apply Units.ext
  change (D.ψ a : k) = ((D.ψ (-a) : k)^2)^2
  rw [sq,sq,← Units.val_mul,← D.add,← Units.val_mul,← D.add,
    show -a + -a + (-a + -a) = a from
      (show ∀ b : ZMod 5, -b + -b + (-b + -b) = b by decide) a]


end
end ACSP.Hurwitz.FiniteModel
