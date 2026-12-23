import ACSP.ComparisonTranslation

namespace ACSP.Inversion.UniversalShift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace ProjectivePair.Cech.LocalFrameMap
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme ComparisonPairing
noncomputable section
set_option maxHeartbeats 4800000
variable {k : Type} [Field k] (C : FirstSpace k) [GrpObj C.overSpace]
    {Y W V : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (line : locallyFreeOne C.L) (t : Lift C D line)
    {H : (C.overSpace ⨯ Y).left.Modules} {M : C.X.Modules}
    (T : Family φ C.L H M) (l : locallyFreeOne H) (m : locallyFreeOne M)
local notation "G" => C.overSpace
variable {z z' w a b : W ⟶ C.overSpace} {s : W ⟶ base k D.R}
    {u : W ⟶ C.overSpace ⨯ Y}

variable [AlgebraicGeometry.IsIntegral C.X] [IsProper C.p]

/-- For fixed z and s, one and the same isomorphism M(z+s) ≅ M(z)
works for every w. Apply cancellation with w variable on G × W,
then use properness before evaluating at each section of G × W → W. -/
theorem translation_independent (e : z * (s ≫ D.inclusionMap) = z') :
    ∃ j : (Scheme.Modules.pullback z'.left).obj M ≅ (Scheme.Modules.pullback z.left).obj M,
      ∀ (w a b : W ⟶ G) (u : W ⟶ G ⨯ Y) (hu : prod.lift w (z ≫ φ) = u)
        (ha : w * z = a) (hb : w * z' = b) (d : a * (s ≫ D.inclusionMap) = b),
        (atPoint T l m (translated_first C D e hu) hb).Respects
          (atPoint T l m hu ha) (Iso.refl _) j (move C D line t a s b d) := by
  let r := (prod.fst : G ⨯ W ⟶ G)
  let q := (prod.snd : G ⨯ W ⟶ W)
  have ep : (q ≫ z) * ((q ≫ s) ≫ D.inclusionMap) = q ≫ z' := by
    rw [Category.assoc,← comp_mul,e]
  have dp : (r * (q ≫ z)) * ((q ≫ s) ≫ D.inclusionMap) = r * (q ≫ z') := by
    rw [_root_.mul_assoc,ep]
  have up := (rfl : prod.lift r ((q ≫ z) ≫ φ) = prod.lift r ((q ≫ z) ≫ φ))
  obtain ⟨J,hJ⟩ := translate_second C D line t T l m ep up rfl rfl dp
  let o := prod.lift z (𝟙 W)
  have oq : o ≫ q = 𝟙 _ := prod.lift_snd _ _
  have oz : o ≫ q ≫ z = z := by rw [← Category.assoc,oq,Category.id_comp]
  have oz' : o ≫ q ≫ z' = z' := by rw [← Category.assoc,oq,Category.id_comp]
  refine ⟨Fiber.reindex (congrArg Over.Hom.left oz') (congrArg Over.Hom.left oz) J,?_⟩
  intro w a b u hu ha hb d
  let f := prod.lift w (𝟙 W)
  have fq : f ≫ q = 𝟙 _ := prod.lift_snd _ _
  have fr : f ≫ r = w := prod.lift_fst _ _
  have fz : f ≫ q ≫ z = z := by rw [← Category.assoc,fq,Category.id_comp]
  have fz' : f ≫ q ≫ z' = z' := by rw [← Category.assoc,fq,Category.id_comp]
  have fs : f ≫ q ≫ s = s := by rw [← Category.assoc,fq,Category.id_comp]
  have fa : f ≫ (r * (q ≫ z)) = a := by rw [comp_mul,fr,fz,ha]
  have fb : f ≫ (r * (q ≫ z')) = b := by rw [comp_mul,fr,fz',hb]
  have fu : f ≫ prod.lift r ((q ≫ z) ≫ φ) = u := by
    rw [prod.comp_lift,fr,← Category.assoc f (q ≫ z),fz,hu]
  have h := specialize T l m f (translated_first C D ep up) rfl up rfl
    (translated_first C D e hu) hb hu ha fr fz' fu fb fr fz fu fa hJ
  have : AlgebraicGeometry.IsIntegral C.overSpace.left := ‹AlgebraicGeometry.IsIntegral C.X›
  have : IsProper C.overSpace.hom := ‹IsProper C.p›
  have eq := Fiber.proper_reindex (X := C.overSpace) (a := z') (b := z) m fq oq J
  rw [reindex_identity,eq,move_natural C D line t _ _ _ f a b s dp d fa fb fs] at h
  exact h

end
end ACSP.Inversion.UniversalShift
