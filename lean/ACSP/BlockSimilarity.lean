import ACSP.BlockPairing

/-! # Conjugation of the local similitude equations -/
namespace ACSP.Picard.Sim.Away.Pairing
open Matrix Shear
open scoped Matrix
noncomputable section
variable {R G : Type} [Field R] [Group G]
local notation "M" => Matrix (Fin 2) (Fin 2) R
local notation "B" => Mat (Matrix (Fin 2) (Fin 2) R)
local notation "L" => GL (Fin 3) (Matrix (Fin 2) (Fin 2) R)

def transform (A : L) (H : B) := dual A.val * H * A.val

theorem transform_mul (A C : L) (H : B) :
    transform (A*C) H = transform C (transform A H) := by
  simp only [transform,Units.val_mul,dual_mul,Matrix.mul_assoc]

theorem transform_smul (A : L) (r : R) (H : B) :
    transform A (r • H) = r • transform A H := by
  rw [transform,Matrix.mul_smul,Matrix.smul_mul,transform]

theorem transform_inj (A : L) : Function.Injective (transform A) := by
  intro H J eq
  have e := congrArg (transform A⁻¹) eq
  rw [← transform_mul,← transform_mul,mul_inv_cancel] at e
  simpa [transform,dual_one] using e

theorem subgroup_conj (μ : G →* Rˣ) (X : G →* L) (P H J : B)
    (g x : G) (co : Commute (X g).val P)
    {s : R} (ns : s ≠ 0) (e : transform (X g) J = s • H) :
    MulAut.conj g x ∈ subgroup μ X P J ↔ x ∈ subgroup μ X P H := by
  have eq : MulAut.conj g x * g = g * x := by
    rw [MulAut.conj_apply,inv_mul_cancel_right]
  have m : μ (MulAut.conj g x) = μ x := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,mul_comm (μ g),mul_inv_cancel_right]
  change (Commute (X (MulAut.conj g x)).val P ∧
      transform (X (MulAut.conj g x)) J = (μ (MulAut.conj g x)).val • J) ↔
    (Commute (X x).val P ∧ transform (X x) H = (μ x).val • H)
  apply and_congr
  · constructor
    · intro h
      have t := co.units_inv_left.mul_left (h.mul_left co)
      rwa [← Units.val_mul,← Units.val_mul,← map_mul,eq,map_mul,
        ← mul_assoc,inv_mul_cancel,one_mul] at t
    intro h
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul]
    exact (co.mul_left h).mul_left co.units_inv_left
  rw [m,← (transform_inj (X g)).eq_iff,← transform_mul,← map_mul,eq,map_mul,
    transform_mul,transform_smul,e,transform_smul,smul_comm (μ x).val s]
  exact (smul_right_injective _ ns).eq_iff

end
end ACSP.Picard.Sim.Away.Pairing
