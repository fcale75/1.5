import ACSP.CechFirstComposition
import ACSP.LineFiberScalar

/-! # Linearity in the morphism defining a pullback -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {k : Type} [Field k] [CharP k 2]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {o : X} {s : X ⟶ X} {w : Y} {v : Y ⟶ Y}
    (D : Atlas X s o) (E : Atlas Y v w)
    {L : X.Modules} {N : Y.Modules} {f : Y ⟶ X}
    (hf : f ≫ p = q) (van : affineAcyclic N)
    (a b : L ⟶ (Scheme.Modules.pushforward f).obj N)
set_option maxHeartbeats 1200000

theorem firstMap_sum {M : X.Modules} (u t : L ⟶ M) (x : firstCohomology p D L) :
    firstMap p D (u + t) x = firstMap p D u x + firstMap p D t x := by
  obtain ⟨z,rfl⟩ := (delta p D L).range.mkQ_surjective x
  have eq : onCycles p D (u+t) z = onCycles p D u z + onCycles p D t z := by
    apply Subtype.ext
    funext J
    change (u+t).app (region D J.val) (z.val J) = _
    rw [Scheme.Modules.Hom.add_app]
    rfl
  exact (congrArg (delta p D M).range.mkQ eq).trans (map_add _ _ _)

theorem pullFirstOver_sum (x : firstCohomology p D L) :
    pullFirstOver hf D E van (a+b) x =
      pullFirstOver hf D E van a x + pullFirstOver hf D E van b x := by
  subst q
  change pullFirst p D E van (a+b) x = pullFirst p D E van a x + pullFirst p D E van b x
  simp only [pullFirst,LinearMap.comp_apply,firstMap_sum,map_add]

theorem pullFirstOver_scalar (c : k) (x : firstCohomology p D L) :
    pullFirstOver hf D E van (scalarMap p L c ≫ a) x =
      c • pullFirstOver hf D E van a x := by
  subst q
  change pullFirst p D E van (scalarMap p L c ≫ a) x = c • pullFirst p D E van a x
  simp only [pullFirst,LinearMap.comp_apply,← firstMap_comp,firstMap_scalar,map_smul]

end
end ACSP.Inversion.ProjectivePair.Cech

