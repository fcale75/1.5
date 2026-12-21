import ACSP.SplitTranslations

/-! # A fixed rational change of basis at a split prime -/
namespace ACSP.QuasiSplit
open Matrix
open scoped Matrix
noncomputable section
local notation "Mat" => Matrix (Fin 3) (Fin 3)
local notation "SL" => Matrix.SpecialLinearGroup (Fin 3)
variable {E : Type} [Field E]
open Depth
variable {P : Type} [Field P] (α : E →+* P)

theorem map_change (A : GL (Fin 3) E) (g : SL E) :
    Matrix.SpecialLinearGroup.map α (changeSL A g) =
      changeSL (GeneralLinearGroup.map α A) (Matrix.SpecialLinearGroup.map α g) := by
  apply Subtype.ext
  change α.mapMatrix (A.val * g.val * (A⁻¹).val) = _
  rw [map_mul,map_mul]
  rfl

theorem change_surjective (A : GL (Fin 3) P) : Function.Surjective (changeSL A) := by
  intro g
  refine ⟨changeSL A⁻¹ g,Subtype.ext ?_⟩
  change A.val * ((A⁻¹).val * g.val * (A⁻¹⁻¹).val) * (A⁻¹).val = _
  rw [inv_inv,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul,mul_assoc,Units.mul_inv,mul_one]

variable [TopologicalSpace P] [IsTopologicalRing P] [CharZero P] [StarRing E]
  {F : Type} [Field F] [Algebra F E]

theorem all_conjugates (sc : ∀ t : F, star (algebraMap F E t) = algebraMap F E t)
    (dense : DenseRange (fun t : F => α (algebraMap F E t)))
    {c J : E} (nc : c ≠ 0) (nj : J ≠ 0) (hj : star J = -J)
    (A : GL (Fin 3) E) (S : Subgroup (SL P)) (cl : IsClosed (S : Set (SL P)))
    (mem : ∀ b y z, star z = -z →
      Matrix.SpecialLinearGroup.map α (changeSL A (translate b c y z)) ∈ S)
    (g : SL P) : g ∈ S := by
  let M := GeneralLinearGroup.map α A
  obtain ⟨h,rfl⟩ := change_surjective M g
  have ct : Continuous (changeSL M) := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  refine dense_translations α sc dense nc nj hj (S.comap (changeSL M)) (cl.preimage ct) ?_ h
  intro b y z hz
  have hm := mem b y z hz
  rw [map_change] at hm
  exact hm

end
end ACSP.QuasiSplit
