import ACSP.PicardInvariantDifferences

/-! # Normalization preserving the prescribed slices -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A B Y : Type} [Field k] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup Y] {X E : Over (Spec (CommRingCat.of k))} [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 2200000
attribute [local instance] PicardProducts.c PicardProducts.a
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) (P : PicardSystem X.left A)
    (S : PicardProducts X)
local notation "cube" => S.universal.faces P S.double S.triple

local notation "snd₀" => (prod.snd : X ⨯ X ⟶ X)
variable {P S}

omit [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem normalize_second (b : S.C) (zero : S.double.pairValue P b (𝟙 X) 1 = 0) :
    ∃ c : S.C, normalized P S.double c ∧ ∀ y : pt ⟶ X,
      S.double.pairValue P c (𝟙 X) (toBase X ≫ y) =
      S.double.pairValue P b (𝟙 X) (toBase X ≫ y) := by
  let a := S.double.pairValue P b 1 (𝟙 X)
  let c := b - P.pullClass S.double (snd₀).left a
  have eq (f g : X ⟶ X) : S.double.pairValue P c f g =
      S.double.pairValue P b f g - P.pullClass P g.left a := by
    unfold c
    rw [pairValue,map_sub,← P.pull_comp S.double P,← Over.comp_left,prod.lift_snd]
    rfl
  refine ⟨c,⟨?_,?_⟩,fun y => ?_⟩
  · rw [eq,zero,P.at_one,sub_zero]
  · rw [eq,show P.pullClass P (Over.Hom.left (𝟙 X)) a = a from P.pull_id _,sub_self]
  rw [eq,P.constant P,sub_zero]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
