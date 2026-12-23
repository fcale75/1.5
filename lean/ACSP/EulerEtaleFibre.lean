import ACSP.DihedralUnramifiedCount
import ACSP.ThetaPolarizationLabels
import ACSP.IsogenyDegreeTower
import ACSP.ProperGroupRigidity

namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap ACSP.TwoLines.FiniteKernel
open FiniteDegree
noncomputable section
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable (b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)
local notation "F" => pullback f b

def fibrePoints : (pt ⟶ F) ≃ {x : pt ⟶ X // x ≫ f = b} where
  toFun x := ⟨x ≫ pullback.fst _ _,by
    have q : x ≫ pullback.snd f b = 𝟙 _ := by
      ext1
      exact (Category.comp_id _).symm.trans (Over.w _)
    rw [Category.assoc,pullback.condition,← Category.assoc,q,Category.id_comp]⟩
  invFun z := pullback.lift z.val (𝟙 _) (z.property.trans (Category.id_comp _).symm)
  left_inv x := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    rw [pullback.lift_snd]
    ext1
    exact ((Category.comp_id _).symm.trans (Over.w _)).symm
  right_inv z := Subtype.ext (pullback.lift_fst _ _ _)

theorem etale_fibre_card [IsFinite f.left] [Etale f.left] [Surjective f.left]
    [IsLocallyNoetherian Y.left] [PreconnectedSpace Y.left] :
    Nat.card {x : pt ⟶ X // x ≫ f = b} = degree f.left := by
  have sq : IsPullback (pullback.fst f b).left (F).hom f.left b.left := by
    have e : (pullback.snd f b).left = (F).hom :=
      (Category.comp_id _).symm.trans (Over.w _)
    rw [← e]
    exact (IsPullback.of_hasPullback f b).map (Over.forget _)
  have : IsFinite (F).hom := MorphismProperty.of_isPullback sq inferInstance
  have : Etale (F).hom := MorphismProperty.of_isPullback sq inferInstance
  obtain ⟨R,_,_,_,⟨e⟩⟩ := coordinates (R := k) (H := F)
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : Etale (base k R).hom := by rw [← Over.w e.hom]; infer_instance
  have : Algebra.Etale k R := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom (algebraMap k R))).mp ‹Etale (base k R).hom›)
  let u := (points e k).trans ((parameterPoint k).homCongr (Iso.refl _))
  rw [← Nat.card_congr (fibrePoints f b),← Nat.card_congr u,Arithmetic.Dihedral.unramified_count]
  let o := IsLocalRing.closedPoint k
  rw [rank_pullback sq o,← Scheme.Hom.finrank_comp_left_of_isIso e.hom.left (F).hom,Over.w]
  change _ = (Spec.map (CommRingCat.ofHom (algebraMap k R))).finrank o
  rw [Scheme.Hom.finrank_SpecMap_algebraMap,Module.rankAtStalk_eq_finrank_of_free]
  rfl

end
end ACSP.Polarization.Euler
