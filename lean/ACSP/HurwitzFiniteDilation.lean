import ACSP.HurwitzAdditiveClasses

/-! # A change of scale transports the action to the chosen finite model -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]
variable {p : ℕ} [Fact p.Prime]

variable (D E : Formulas (ZMod p) k) (s : ZMod p) (hs : s ≠ 0)
    (rel : ∀ b, E.ψ (s^2*b) = D.ψ b)
    (odd : Odd (Fintype.card (ZMod p))) (two : (2:ZMod p) ≠ 0)

def dilate : Functions (ZMod p) k →ₗ[k] Functions (ZMod p) k where
  toFun f x := f (s • x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hs in
omit [CharP k 2] in
theorem dilate_injective : Function.Injective (dilate (k := k) s) := by
  intro f g h
  funext x
  obtain ⟨y,rfl⟩ := (Equiv.smulRight (β := Space (ZMod p)) hs).surjective x
  exact congrFun h y

include hs rel odd two

theorem dilate_swap (f : Functions (ZMod p) k) :
    dilate s (E.Ω (Sp.swap (Fin 3) 1) f) = D.Ω (Sp.swap (Fin 3) 1) (dilate s f) := by
  funext x
  change E.Ω _ f (s • x) = _
  rw [swap_formula E odd two,swap_formula D odd two]
  symm
  apply Fintype.sum_equiv (Equiv.smulRight hs)
  intro y
  change _ = (E.ψ (-((s • x) ⬝ᵥ (s • y))) : k) * f (s • y)
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_two,
    ← mul_neg,rel]
  rfl

theorem dilate_equivariant (g : GroupSp (Fin 3) (ZMod p)) (f : Functions (ZMod p) k) :
    dilate s (E.Ω g f) = D.Ω g (dilate s f) := by
  apply LocalModel.on_generators
  · intro B h v
    funext x
    change E.Ω _ v (s • x) = _
    rw [LocalModel.reducedShear,E.shear,D.shear,quadratic_scale,rel]
    rfl
  exact dilate_swap D E s hs rel odd two

end
end ACSP.Hurwitz.FiniteModel
