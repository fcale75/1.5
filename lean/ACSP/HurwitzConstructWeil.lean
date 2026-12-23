import ACSP.HurwitzPairsOnto

/-! # Construction of the finite Weil representation in characteristic two

Projection onto the symplectic matrix is an isomorphism.
Invert it and take the operator component.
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
variable [CharP k 2] (odd : Odd (Fintype.card F)) (two : (2 : F) ≠ 0)

def identify : pairs ψ ≃* J₃ :=
  MulEquiv.ofBijective (first ψ) ⟨first_injective ψ add nt,first_onto ψ add nt odd two⟩

def action : J₃ →* (Ops) :=
  (second ψ).comp (identify ψ add nt odd two).symm.toMonoidHom

theorem action_eq (g : J₃) (U : Ops) (cov : Covariant ψ g U) (norm : Normalized U) :
    action ψ add nt odd two g = U := by
  let q : pairs ψ := ⟨(g,U),cov,norm⟩
  let e := identify ψ add nt odd two
  change second ψ (e.symm (e q)) = U
  rw [e.symm_apply_apply]
  rfl

def model : Formulas F k where
  ψ := ψ
  add := add
  nt := nt
  Ω := action ψ add nt odd two
  shear B h f x := by
    rw [action_eq ψ add nt odd two _ _ (shear_cov ψ add two B h) (shear_normal ψ add B)]
    exact shear_value ψ B f x
  fourier i f := by
    rw [action_eq ψ add nt odd two _ _ (fourier_cov ψ add nt odd two i)
      (fourier_normal ψ add nt odd two i)]
    rfl

include odd two in
theorem unique_action (D : Formulas F k) (g : J₃) :
    D.Ω g = action D.ψ D.add D.nt odd two g := by
  symm
  refine action_eq D.ψ D.add D.nt odd two _ _ (finite_covariance D two g) ⟨?_,?_⟩
  · intro f
    have r (h : Functions F k) : reflect h = D.Ω Sp.Parameter.negation h :=
      funext (fun x => (D.sign odd h x).symm)
    rw [r,r,← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
      Sp.Parameter.negation_central]
  intro f h
  exact D.origin odd two g f ((norm_zero f).mpr (fun x => (congrFun h x).symm))

end
end ACSP.Hurwitz.FiniteModel.Construction
