import ACSP.AlbertSpace

/-! # Transporting the automorphism group of an Albert algebra -/
namespace ACSP.Cayley.Double
noncomputable section
variable {F V W : Type} [Field F] [CharZero F]
    [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V]
    {h : Fin 3 → Fˣ} {S : ScalarStar F V}
    [AddCommGroup W] [Module F W] (μ : W → W → W)
local notation "J" => space h S

def productGroup (F : Type) [Field F] [Module F W] (μ : W → W → W) :
    Subgroup (W ≃ₗ[F] W) where
  carrier := {g | ∀ x y, g (μ x y) = μ (g x) (g y)}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb x y
    rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,LinearEquiv.mul_apply,hb,ha]
  inv_mem' := by
    intro g hg x y
    change g.symm (μ x y) = μ (g.symm x) (g.symm y)
    apply g.injective
    rw [g.apply_symm_apply,hg,g.apply_symm_apply,g.apply_symm_apply]

variable (e : W ≃ₗ[F] space h S) (prod : ∀ x y, e (μ x y) = jordan (e x) (e y))

theorem jordan_diagonal (x : J) : jordan x x = sq x := by
  apply Subtype.ext
  rw [jordan_apply,← two_smul F,inv_smul_smul₀ two_ne_zero]
  rfl

omit [CharZero F] in
include prod in
theorem product_symm (x y : J) : e.symm (jordan x y) = μ (e.symm x) (e.symm y) := by
  apply e.injective
  rw [e.apply_symm_apply,prod,e.apply_symm_apply,e.apply_symm_apply]

def productEquiv (p : ∀ x y, e (μ x y) = jordan (e x) (e y)) :
    productGroup F μ ≃* automorphisms h S where
  toFun g := ⟨(e.symm.trans g.val).trans e,by
    intro x
    simp only [LinearEquiv.trans_apply,← jordan_diagonal,product_symm μ e p]
    exact (congrArg e (g.property _ _)).trans (p _ _)⟩
  invFun g := ⟨(e.trans g.val).trans e.symm,by
    intro x y
    simp only [LinearEquiv.trans_apply,p,preserve,product_symm μ e p]⟩
  left_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    simp
  right_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    simp
  map_mul' g f := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    simp

end
end ACSP.Cayley.Double
