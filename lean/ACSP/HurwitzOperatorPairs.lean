import ACSP.HurwitzArithmeticDimensions

/-! # Normalized intertwiners

Keep the symplectic matrix and the operator together. Reflection
commutes with the operator. On even functions it preserves the
value at zero. These conditions fix the scalar in characteristic two.
-/

namespace ACSP.Hurwitz.FiniteModel.Construction
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F


local notation "W₃" => Vec (Fin 3) F

local notation "Ops" => Functions F k ≃ₗ[k] Functions F k
variable (ψ : F → kˣ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ a, ψ a ≠ 1)

def reflect (f : Functions F k) : Functions F k := fun x => f (-x)

def shift (w : W₃) (f : Functions F k) (x : Space F) : k :=
  let u := w ∘ Sum.inl
  let v := w ∘ Sum.inr
  (ψ (phaseAt u v x) : k) * f (x-v)

def Covariant (g : J₃) (U : Ops) : Prop :=
  ∀ w f, U (shift ψ w f) = shift ψ (act g w) (U f)

def Normalized (U : Ops) : Prop :=
  (∀ f, reflect (U f) = U (reflect f)) ∧ (∀ f, reflect f = f → U f 0 = f 0)

omit [Fintype F] in
theorem normalized_mul {U V : Ops} (hu : Normalized U) (hv : Normalized V) :
    Normalized (U*V) := by
  constructor
  · intro f
    rw [LinearEquiv.mul_apply,hu.1,hv.1,LinearEquiv.mul_apply]
  intro f h
  rw [LinearEquiv.mul_apply,hu.2 _ ((hv.1 f).trans (congrArg V h)),hv.2 f h]

omit [Fintype F] in
theorem normalized_inv {U : Ops} (hu : Normalized U) : Normalized U⁻¹ := by
  have eq (f : Functions F k) : reflect (U⁻¹ f) = U⁻¹ (reflect f) := by
    apply U.injective
    rw [← hu.1]
    simp
  refine ⟨eq,?_⟩
  intro f h
  have e := hu.2 (U⁻¹ f) ((eq f).trans (congrArg (fun v => U⁻¹ v) h))
  simpa using e.symm

def pairs : Subgroup (J₃ × (Ops)) where
  carrier := {p | Covariant ψ p.1 p.2 ∧ Normalized p.2}
  one_mem' := by
    refine ⟨?_,fun _ => rfl,fun _ _ => rfl⟩
    intro w f
    rw [Prod.fst_one,act_one]
    rfl
  mul_mem' := by
    rintro ⟨g,U⟩ ⟨h,V⟩ ⟨hg,hu⟩ ⟨hh,hv⟩
    refine ⟨?_,normalized_mul hu hv⟩
    intro w f
    change (U*V) (shift ψ w f) = shift ψ (act (g*h) w) ((U*V) f)
    rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,act_mul,hh w f,hg]
  inv_mem' := by
    rintro ⟨g,U⟩ ⟨hg,hu⟩
    refine ⟨?_,normalized_inv hu⟩
    intro w f
    apply U.injective
    change U (U⁻¹ (shift ψ w f)) = U (shift ψ (act g⁻¹ w) (U⁻¹ f))
    change Covariant ψ g U at hg
    rw [hg,← act_mul,mul_inv_cancel,act_one]
    simp

def first : pairs ψ →* J₃ := (MonoidHom.fst _ _).comp (pairs ψ).subtype

def second : pairs ψ →* (Ops) := (MonoidHom.snd _ _).comp (pairs ψ).subtype

end
end ACSP.Hurwitz.FiniteModel.Construction
