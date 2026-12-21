import ACSP.PolarizedBall
import ACSP.ComplexBasis

/-! # Equivariance of the description by complex structures -/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I

open Sim QuasiSplit Shear

theorem operator_generator (v : Line) (a : ℂ) (ha : a ≠ 0) (x : V) :
    operator v x =
      ι • (x - (2 * pair x (a • v.val) / pair (a • v.val) (a • v.val)) • (a • v.val)) := by
  have ne : (height v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (height_pos v).ne'
  have na := (map_ne_zero conj).mpr ha
  rw [pair_smul,pair_smul_right,pair_smul_right,self_height,smul_smul]
  have eq : 2 * (conj a * pair x v.val) / (a * (conj a * -(height v : ℂ))) * a =
      -(2 * pair x v.val / (height v : ℂ)) := by
    field_simp
  rw [eq,neg_smul,sub_neg_eq_add,operator]

theorem operator_normalize (x u : V) (hu : form u < 0) :
    operator (normalize u hu) x = ι • (x - (2 * pair x u / pair u u) • u) := by
  rw [operator_generator _ _ (first_ne hu),normalize_spec]

variable {E : Type} [Field E] [StarRing E] [Algebra ℚ E]
    (φ : E →+* ℂ) (st : ∀ x, φ (star x) = conj (φ x))

theorem operator_act (g : GU (witt (1:E))) (v : Line) (x : V) :
    operator (act φ st g v) (mat φ g *ᵥ x) = mat φ g *ᵥ operator v x := by
  have ne : (multiplier g : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (positive_multiplier φ st g).ne'
  rw [act,operator_normalize,pair_move φ st,pair_move φ st,mul_left_comm,
    mul_div_mul_left _ _ ne,operator_generator v 1 one_ne_zero,one_smul,
    mulVec_smul,mulVec_sub,mulVec_smul]

variable {H : Mat E} {R : GL (Fin 3) ℂ} (basis : pullForm R (witt (1:ℂ)) = φ.mapMatrix H)

def conjugateStructure (g : GU H) (J : Structures) : Structures :=
  polarizedBall (act (RingHom.id ℂ) (fun _ => rfl) (atInfinity φ st basis g) (polarizedBall.symm J))

theorem conjugateStructure_apply (g : GU H) (J : Structures) (x : V) :
    (conjugateStructure φ st basis g J).val ((atInfinity φ st basis g).val.2.val *ᵥ x) =
      (atInfinity φ st basis g).val.2.val *ᵥ J.val x := by
  obtain ⟨v,rfl⟩ := polarizedBall.surjective J
  rw [conjugateStructure,Homeomorph.symm_apply_apply]
  exact operator_act (RingHom.id ℂ) (fun _ => rfl) (atInfinity φ st basis g) v x

end
end ACSP.Picard.NegativeLines
