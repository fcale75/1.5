import ACSP.NewvectorMatrix
import ACSP.PrincipalCharacterPeriod

/-! # From a newvector of conductor at most two to a principal fixed vector -/
namespace ACSP.ClassSet
open Matrix Filter Topology Detection Picard Weil Sp.Line
noncomputable section
variable {P k Y : Type} [NormedField P] [IsUltrametricDist P] [Field k]
    [AddCommGroup Y] [Module k Y]

variable (τ : GL (Fin 2) P →* Y ≃ₗ[k] Y) (ω : Pˣ →* kˣ)

def hasNewLevel (r : ℝ) (n a : ℕ) : Prop :=
  ∃ y : Y, y ≠ 0 ∧ ∀ g, newLevel r a g →
    (ω (GeneralLinearGroup.det g) ^ n).val • τ g y = y

/-- The least level at which the twist by the nth power of the central
character has a K₁-fixed vector. The number r is the norm of a uniformizer. -/
def centralConductor (n a : ℕ) : Prop :=
  ∃ π : P, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ (∀ z : P, ‖z‖ < 1 → ‖z‖ ≤ ‖π‖) ∧
    IsLeast {b | hasNewLevel τ ω ‖π‖ n b} a

theorem newvector_principal {O : Subring P} (bound : ∀ z ∈ O, ‖z‖ ≤ 1)
    {m : ℕ} (nz : (m:P) ≠ 0) (small : ‖(m:P)‖ < 1)
    (central : ∀ c y, τ (GeneralLinearGroup.scalar (Fin 2) c) y = (ω c).val • y)
    {n a : ℕ} (kill : ∀ c : Pˣ, ‖c.val - 1‖ < 1 → ω c ^ (2*n+1) = 1)
    (level : centralConductor τ ω n a) (le : a ≤ 2) :
    ∃ z : Y, z ≠ 0 ∧ ∀ g ∈ principalGL O m,
      (ω (GeneralLinearGroup.det g) ^ n).val • τ g z = z := by
  obtain ⟨π,_,lt,maxi,mem,_⟩ := level
  obtain ⟨y,ny,fix⟩ := mem
  let u := Units.mk0 (m:P) nz
  let d := moveDiagonal u
  refine ⟨τ d⁻¹ y,fun h => ny ((τ d⁻¹).injective (h.trans (map_zero _).symm)),?_⟩
  intro g hg
  obtain ⟨c,hc,h,kh,eq⟩ := principal_newLevel bound u rfl (maxi _ small) lt le hg
  have det : GeneralLinearGroup.det g = c^2 * GeneralLinearGroup.det h := by
    have e := congrArg GeneralLinearGroup.det eq
    rw [map_mul,map_mul,map_inv,mul_comm _ (GeneralLinearGroup.det g),mul_inv_cancel_right,
      map_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin] at e
    exact e
  have id : g * d⁻¹ = d⁻¹ * (GeneralLinearGroup.scalar (Fin 2) c * h) := by
    rw [← eq,mul_assoc d g,inv_mul_cancel_left]
  have sc : (ω (GeneralLinearGroup.det g) ^ n).val * (ω c).val =
      (ω (GeneralLinearGroup.det h) ^ n).val := by
    rw [det,map_mul,map_pow,mul_pow,← pow_mul,Units.val_mul,mul_comm _ (ω c).val,
      ← mul_assoc,← Units.val_mul,← pow_succ',kill c hc,Units.val_one,one_mul]
  rw [← LinearEquiv.mul_apply,← map_mul,id,map_mul,LinearEquiv.mul_apply,← map_smul,
    map_mul,LinearEquiv.mul_apply,central,smul_smul,sc,fix h kh]

end
end ACSP.ClassSet
