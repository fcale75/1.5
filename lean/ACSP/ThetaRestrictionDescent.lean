import ACSP.ThetaRestrictionCover

namespace ACSP.Inversion.KernelCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj ACSP.TwoLines.FiniteKernel
open ProjectivePair.Cech PicardSystem
noncomputable section
set_option maxHeartbeats 2700000
variable {k : Type} [Field k] {X Y T : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {φ : X ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (H : (X ⨯ Y).left.Modules) (x : T ⟶ X)
local notation "g" => prod.map (𝟙 T) φ
local notation "π" => (prod.fst : T ⨯ X ⟶ T)
local notation "ρ" => (prod.snd : T ⨯ X ⟶ X)

theorem invariant_descends [IsFinite φ.left] [Flat φ.left] [Surjective φ.left]
    (line : LocalFrameMap.locallyFreeOne H) (inv : D.invariantComparison H x) :
    trivialAt H x := by
  obtain ⟨j,hj⟩ := inv
  let sq := parameter_cover φ T
  have h : IsPullback (ρ).left (g).left φ.left (prod.snd : T ⨯ Y ⟶ Y).left :=
    sq.map (Over.forget _)
  have : IsFinite (g).left := MorphismProperty.of_isPullback h inferInstance
  have : Flat (g).left := MorphismProperty.of_isPullback h inferInstance
  have : Surjective (g).left := MorphismProperty.of_isPullback h inferInstance
  let p := (prod.fst : (T ⨯ X) ⨯ base k D.R ⟶ T ⨯ X)
  let q := D.kernelAction sq
  have pg : q ≫ g = p ≫ g := D.kernelAction_second sq
  have e (m : T ⟶ X) : q ≫ slicePoint φ m = p ≫ slicePoint φ m := by
    rw [← slice_eq,← Category.assoc,pg,Category.assoc]
  have first : q ≫ π = p ≫ π := by
    have w := congrArg (fun a => a ≫ prod.fst) pg
    simpa only [Category.assoc,prod.map_fst,Category.comp_id] using w
  have k := hj p q prod.snd first (D.kernelAction_first sq) (e x) (e 1)
  exact Fiber.descend_fibers H line (D.kernelAction_scheme sq)
    (prod.map x (𝟙 Y)).left (prod.map (1 : T ⟶ X) (𝟙 Y)).left
    (congrArg Over.Hom.left (slice_eq x)) (congrArg Over.Hom.left (slice_eq (1 : T ⟶ X)))
    rfl rfl (congrArg Over.Hom.left (e x)) (congrArg Over.Hom.left (e 1)) j k

end
end ACSP.Inversion.KernelCoordinates
