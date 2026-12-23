import ACSP.ComparisonFibers

namespace ACSP.Inversion.ComparisonPairing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 3000000
variable {k : Type} [Field k] {X Y W V : Over (Spec (CommRingCat.of k))}
    [GrpObj X] {φ : X ⟶ Y} {L M : X.left.Modules} {H : (X ⨯ Y).left.Modules}
variable (T : Family φ L H M) (l : locallyFreeOne H) (m : locallyFreeOne M)
    {w z a : W ⟶ X} {u : W ⟶ X ⨯ Y}

variable {w' z' a' : W ⟶ X} {u' : W ⟶ X ⨯ Y}
    {w₁ z₁ a₁ w₂ z₂ a₂ : V ⟶ X} {u₁ u₂ : V ⟶ X ⨯ Y}

theorem specialize (g : V ⟶ W)
    (hu : prod.lift w (z ≫ φ) = u) (ha : w * z = a)
    (hu' : prod.lift w' (z' ≫ φ) = u') (ha' : w' * z' = a')
    (hu₁ : prod.lift w₁ (z₁ ≫ φ) = u₁) (ha₁ : w₁ * z₁ = a₁)
    (hu₂ : prod.lift w₂ (z₂ ≫ φ) = u₂) (ha₂ : w₂ * z₂ = a₂)
    (gw : g ≫ w = w₁) (gz : g ≫ z = z₁) (gu : g ≫ u = u₁) (ga : g ≫ a = a₁)
    (gw' : g ≫ w' = w₂) (gz' : g ≫ z' = z₂) (gu' : g ≫ u' = u₂) (ga' : g ≫ a' = a₂)
    {i : (Scheme.Modules.pullback u.left).obj H ≅ (Scheme.Modules.pullback u'.left).obj H}
    {j : (Scheme.Modules.pullback z.left).obj M ≅ (Scheme.Modules.pullback z'.left).obj M}
    {b : (Scheme.Modules.pullback a.left).obj L ≅ (Scheme.Modules.pullback a'.left).obj L}
    (eq : (atPoint T l m hu ha).Respects (atPoint T l m hu' ha') i j b) :
    (atPoint T l m hu₁ ha₁).Respects (atPoint T l m hu₂ ha₂)
      (Fiber.reindex (congrArg Over.Hom.left gu) (congrArg Over.Hom.left gu') i)
      (Fiber.reindex (congrArg Over.Hom.left gz) (congrArg Over.Hom.left gz') j)
      (Fiber.reindex (congrArg Over.Hom.left ga) (congrArg Over.Hom.left ga') b) :=
  T.fiber_respects l m (g := g.left)
    (first hu) (congrArg Over.Hom.left (prod.lift_snd w z)) (third ha)
    (first hu') (congrArg Over.Hom.left (prod.lift_snd w' z')) (third ha')
    (first hu₁) (congrArg Over.Hom.left (prod.lift_snd w₁ z₁)) (third ha₁)
    (first hu₂) (congrArg Over.Hom.left (prod.lift_snd w₂ z₂)) (third ha₂)
    (change_point gw gz) (congrArg Over.Hom.left gu)
    (congrArg Over.Hom.left gz) (congrArg Over.Hom.left ga)
    (change_point gw' gz') (congrArg Over.Hom.left gu')
    (congrArg Over.Hom.left gz') (congrArg Over.Hom.left ga') eq

end
end ACSP.Inversion.ComparisonPairing
