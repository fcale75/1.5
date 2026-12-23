import ACSP.EulerEtaleFibre

namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap ACSP.TwoLines.FiniteKernel
open FiniteDegree
noncomputable section
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable [GrpObj X] [GrpObj Y] [IsProper X.hom] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral X.left]

theorem deck_at_origin (x : pt ⟶ X) :
    x ∈ deckSubgroup f ↔ x ≫ f = (1 : pt ⟶ X) ≫ f := by
  change rightTranslate x ≫ f = f ↔ _
  constructor
  · intro h
    have t := congrArg (fun v => (1 : pt ⟶ X) ≫ v) h
    simpa only [← Category.assoc,translate_point,_root_.one_mul] using t
  · intro h
    apply proper_ext
    intro a
    rw [← Category.assoc,translate_point]
    simpa only [_root_.mul_one] using (Rigidity.fibres f x 1 h a)

theorem deck_degree [IsFinite f.left] [Etale f.left] [Surjective f.left]
    [AlgebraicGeometry.IsIntegral Y.left] : Nat.card (deckSubgroup f) = degree f.left := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let e : deckSubgroup f ≃ {x : pt ⟶ X // x ≫ f = (1 : pt ⟶ X) ≫ f} :=
    Equiv.subtypeEquivRight (deck_at_origin f)
  exact (Nat.card_congr e).trans (etale_fibre_card f _)

end
end ACSP.Polarization.Euler
