import ACSP.OddFirstFactor

/-! # A split projection exhibits the full scheme as a product with its kernel -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (p : X ⟶ Y) [IsMonHom p] (i : Y ⟶ X) [IsMonHom i] (split : i ≫ p = 𝟙 Y)
set_option maxHeartbeats 1200000

namespace Projection
local notation "Z" => equalizer p (1 : X ⟶ Y)

abbrev inclusion : Z ⟶ X := equalizer.ι p 1

omit [GrpObj X] [IsMonHom p] in
theorem inclusion_p : inclusion p ≫ p = 1 :=
  (equalizer.condition p 1).trans (comp_one _)

def first (split : i ≫ p = 𝟙 Y) : X ⟶ Z :=
  equalizer.lift ((𝟙 X) / (p ≫ i)) (by
    rw [GrpObj.div_comp,Category.id_comp,Category.assoc,split,Category.comp_id,
      div_self',comp_one])

omit [IsMonHom i] in
theorem first_inclusion : first p i split ≫ inclusion p = (𝟙 X) / (p ≫ i) :=
  equalizer.lift_ι _ _

theorem inclusion_first : inclusion p ≫ first p i split = 𝟙 Z := by
  apply (cancel_mono (inclusion p)).mp
  rw [Category.assoc,first_inclusion,GrpObj.comp_div,Category.comp_id,
    ← Category.assoc,inclusion_p,one_comp,div_one,Category.id_comp]

def sumMap : Z ⨯ Y ⟶ X :=
  (prod.fst ≫ inclusion p) * (prod.snd ≫ i)

include split in
omit [IsMonHom i] in
theorem sum_p : sumMap p i ≫ p = prod.snd := by
  rw [sumMap,mul_comp,Category.assoc,Category.assoc,inclusion_p,comp_one,
    split,Category.comp_id,_root_.one_mul]

def decomposition (split : i ≫ p = 𝟙 Y) : X ≅ Z ⨯ Y where
  hom := prod.lift (first p i split) p
  inv := sumMap p i
  hom_inv_id := by
    rw [sumMap,comp_mul,← Category.assoc,prod.lift_fst,first_inclusion,← Category.assoc,
      prod.lift_snd,div_mul_cancel]
  inv_hom_id := by
    apply prod.hom_ext
    · apply (cancel_mono (inclusion p)).mp
      rw [Category.assoc _ _ prod.fst,prod.lift_fst,Category.assoc,first_inclusion,GrpObj.comp_div,
        Category.comp_id,← Category.assoc,sum_p p i split,Category.id_comp,sumMap,mul_div_cancel_right]
    · rw [Category.assoc,prod.lift_snd,sum_p p i split,Category.id_comp]

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
