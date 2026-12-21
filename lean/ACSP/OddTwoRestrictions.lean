import ACSP.OddCubeTranslations
import ACSP.OddKernelStabilizer

/-! # A translation preserving both restrictions preserves the full class -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {L : X.left.Modules} {H : Type} [AddCommGroup H]
    (V : PicardValues L H)
    (classes : ∀ f g : X ⟶ X, Nonempty ((Scheme.Modules.pullback f.left).obj L ≅
      (Scheme.Modules.pullback g.left).obj L) → V.value f = V.value g)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 1200000

include classes in
theorem PicardValues.shift_value (x : pt ⟶ X) (b : X ⟶ Y) (j : Y ⟶ X)
    (h : (Scheme.Modules.pullback (j ≫ rightTranslate x).left).obj L ≅
      (Scheme.Modules.pullback j.left).obj L) :
    V.value ((b ≫ j) * (toBase X ≫ x)) = V.value (b ≫ j) := by
  have eq : b ≫ (j ≫ rightTranslate x) = (b ≫ j) * (toBase X ≫ x) := by
    rw [← Category.assoc,rightTranslate,comp_mul,Category.comp_id,
      ← Category.assoc (b ≫ j),comp_toBase]
  apply classes
  exact ⟨(compositePull L (g := b.left) (f := (j ≫ rightTranslate x).left)
    (congrArg (fun a : X ⟶ X => a.left) eq)).symm ≪≫
    (Scheme.Modules.pullback b.left).mapIso h ≪≫
    compositePull L (g := b.left) (f := j.left) rfl⟩

include classes in
theorem PicardValues.two_restrictions (x : pt ⟶ X) (a : X ⟶ Z) (i : Z ⟶ X)
    (b : X ⟶ Y) (j : Y ⟶ X) (split : (a ≫ i) * (b ≫ j) = 𝟙 X)
    (left : (Scheme.Modules.pullback (i ≫ rightTranslate x).left).obj L ≅
      (Scheme.Modules.pullback i.left).obj L)
    (right : (Scheme.Modules.pullback (j ≫ rightTranslate x).left).obj L ≅
      (Scheme.Modules.pullback j.left).obj L) :
    V.value (rightTranslate x) = V.value (𝟙 X) := by
  have e := V.cube (a ≫ i) (b ≫ j) (toBase X ≫ x)
  rw [split,V.shift_value classes x a i left,V.shift_value classes x b j right,
    V.constant,sub_zero] at e
  unfold rightTranslate
  rw [e]
  abel

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
