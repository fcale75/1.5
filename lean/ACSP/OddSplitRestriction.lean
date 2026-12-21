import ACSP.OddSliceBundle
import ACSP.PicardOddReflection
import ACSP.OddCubeTranslations

/-! # Restricting to a translate of a split factor by an odd order point -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsCommMonObj X] {L : X.left.Modules}
    {A : Type} [AddCommGroup A] (V : PicardValues L A)
    (i : Y ⟶ X) (r : X ⟶ Y) (split : i ≫ r = 𝟙 Y)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 1000000

include split in
theorem PicardValues.restrict_translate (x : pt ⟶ X)
    {n : ℕ} (odd : Odd n) (kill : x^n = 1)
    (even : V.value ((r ≫ i) * (toBase X ≫ x)) =
      V.value ((r ≫ i) * (toBase X ≫ x)⁻¹)) :
    Nonempty ((Scheme.Modules.pullback (i ≫ rightTranslate x).left).obj L ≅
      (Scheme.Modules.pullback i.left).obj L) := by
  have tor : (toBase X ≫ x)^n = 1 := by rw [← comp_pow,kill,comp_one]
  have neg : V.value (toBase X ≫ x)⁻¹ = 0 := by
    have hx : toBase X ≫ x⁻¹ = (toBase X ≫ x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← comp_mul,inv_mul_cancel,comp_one]
    rw [← hx,V.constant]
  obtain ⟨e⟩ := V.same _ _ (V.law.reflection even (V.constant x) neg odd tor)
  have a : i ≫ ((r ≫ i) * (toBase X ≫ x)) = i ≫ rightTranslate x := by
    rw [rightTranslate,comp_mul,comp_mul,← Category.assoc,split,
      Category.id_comp,Category.comp_id]
  have b : i ≫ r ≫ i = i := by rw [← Category.assoc,split,Category.id_comp]
  exact ⟨(compositePull L (g := i.left) (f := ((r ≫ i) * (toBase X ≫ x)).left)
      (congrArg (fun d : Y ⟶ X => d.left) a)).symm ≪≫
    (Scheme.Modules.pullback i.left).mapIso e ≪≫
      compositePull L (g := i.left) (f := (r ≫ i).left)
        (congrArg (fun d : Y ⟶ X => d.left) b)⟩

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
