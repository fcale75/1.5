import ACSP.ReductionLifts

/-! # Conjugation by a matrix reducing to the identity -/
namespace ACSP.Arithmetic.SLReduction
open Filter Topology Matrix IsLocalRing
noncomputable section
variable {R : Type} [CommRing R] [IsLocalRing R]
local notation "G" => SpecialLinearGroup (Fin 2) R
local notation "k" => ResidueField R
local notation "π" => residue R
local notation "m" => maximalIdeal R

omit [IsLocalRing R] in
def change (b : GL (Fin 2) R) (g : G) : G :=
  ⟨b.val * g.val * b.inv,by
    rw [det_mul,det_mul,g.property,mul_one,← det_mul,b.val_inv,det_one]⟩

omit [IsLocalRing R] in
def action (b : GL (Fin 2) R) : G ≃* G where
  toFun := change b
  invFun := change b⁻¹
  left_inv g := by
    apply Subtype.ext
    change b.inv * (b.val * g.val * b.inv) * b.val = g.val
    rw [← mul_assoc,← mul_assoc,b.inv_val,one_mul,mul_assoc,b.inv_val,mul_one]
  right_inv g := by
    apply Subtype.ext
    change b.val * (b.inv * g.val * b.val) * b.inv = g.val
    rw [← mul_assoc,← mul_assoc,b.val_inv,one_mul,mul_assoc,b.val_inv,mul_one]
  map_mul' g h := by
    apply Subtype.ext
    change b.val * (g.val * h.val) * b.inv = b.val * g.val * b.inv * (b.val * h.val * b.inv)
    simp only [mul_assoc,← mul_assoc b.inv b.val,b.inv_val,one_mul]

theorem action_red (b : GL (Fin 2) R) (hb : (π).mapMatrix b.val = 1) (g : G) :
    SpecialLinearGroup.map π (action b g) = SpecialLinearGroup.map π g := by
  have hi := congrArg (π).mapMatrix b.val_inv
  rw [map_mul,hb,one_mul,map_one] at hi
  apply Subtype.ext
  change (π).mapMatrix (b.val * g.val * b.inv) = (π).mapMatrix g.val
  rw [map_mul,map_mul,hb,hi,one_mul,mul_one]

theorem unit_lift (A : Matrix (Fin 2) (Fin 2) R) (h : (π).mapMatrix A = 1) :
    ∃ b : GL (Fin 2) R, b.val = A := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [RingHom.map_det,h,det_one]
  exact one_ne_zero

end
end ACSP.Arithmetic.SLReduction

