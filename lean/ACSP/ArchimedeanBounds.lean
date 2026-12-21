import ACSP.ComplexBasis

/-!
# Bounds at the distinguished complex embedding

Transport the estimate on the negative lines through the chosen
complex change of basis. The bound can depend on the embedding
and on the entry of the matrix.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
open Sim QuasiSplit Shear
variable {E : Type} [Field E] [StarRing E] [Algebra ℚ E]
    {H : Mat E} (φ : E →+* ℂ) (st : ∀ x, φ (star x) = conj (φ x))
local notation "J" => witt (1 : ℂ)
open Transport

def changeBound (R : GL (Fin 3) ℂ) (B : ℝ) (i j : Fin 3) :=
  ∑ l, (∑ u, ‖R.inv i u‖ * B) * ‖R.val l j‖

theorem change_bound (R : GL (Fin 3) ℂ) {B : ℝ} {M : Mat ℂ}
    (h : ∀ i j, ‖M i j‖ ≤ B) (i j : Fin 3) :
    ‖(R.inv * M * R.val) i j‖ ≤ changeBound R B i j := by
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro l _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro u _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h u l) (norm_nonneg _)

variable {R : GL (Fin 3) ℂ} (basis : pullForm R (witt (1:ℂ)) = φ.mapMatrix H)

theorem bound_at {K L : Set (domainAt φ st basis).D}
    (k : IsCompact K) (l : IsCompact L) (i j : Fin 3) :
    ∃ B : ℝ, ∀ g : GU H, g.val.1 = 1 → meets g K L →
      ‖φ (g.val.2.val i j)‖ ≤ B := by
  obtain ⟨B,b⟩ := transfer_bound (K := K) (L := L) k l
  refine ⟨changeBound R B i j,?_⟩
  rintro g one ⟨v,hv,hw⟩
  let a := atInfinity φ st basis g
  have e : a.val.1 = 1 := by
    change (1:ℚˣ) * g.val.1 * (1:ℚˣ)⁻¹ = _
    rw [one,inv_one,one_mul,one_mul]
  have u (r s : Fin 3) : ‖a.val.2.val r s‖ ≤ B := by
    have h := b v hv (act (RingHom.id ℂ) (fun _ => rfl) a v) hw s _
      (majorant_move (RingHom.id ℂ) (fun _ => rfl) a e v (basisVec s))
    rw [basisVec,mulVec_single_one] at h
    exact (norm_le_pi_norm ((mat (RingHom.id ℂ) a).col s) r).trans h
  change ‖φ.mapMatrix g.val.2.val i j‖ ≤ _
  rw [undo φ st basis g]
  exact change_bound R u i j

end
end ACSP.Picard.NegativeLines
