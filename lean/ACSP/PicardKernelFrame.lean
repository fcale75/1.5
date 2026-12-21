import ACSP.PicardFamilyPoints
import ACSP.DeckClassCharacter

/-! # Trivializing the normalized translation family over the scheme kernel

For two sections with equal images in the parameter scheme, the pullbacks
of the normalized family agree. Compare a kernel point with the identity.
This argument uses no reducedness condition on the test scheme. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
noncomputable section
variable {k A B : Type} [Field k] [AddCommGroup A] [AddCommGroup B]
    {X Y Z : Over (Spec (CommRingCat.of k))}
    (H : Poincare X) (P : PicardSystem X.left A) (Q : PicardSystem (X ⨯ X).left B)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)
local notation "incl" y => prod.lift (𝟙 X) (toBase X ≫ y)
set_option maxHeartbeats 2500000

theorem same_pullback {U V W : Scheme.{0}} (f g : U ⟶ V) (t : V ⟶ W)
    (e : f ≫ t = g ≫ t) {L : W.Modules} {M : V.Modules}
    (i : (Scheme.Modules.pullback t).obj L ≅ M) :
    Nonempty ((Scheme.Modules.pullback f).obj M ≅ (Scheme.Modules.pullback g).obj M) := by
  refine ⟨(Scheme.Modules.pullback f).mapIso i.symm ≪≫
    (Scheme.Modules.pullbackComp f t).app L ≪≫ ?_ ≪≫
    (Scheme.Modules.pullbackComp g t).symm.app L ≪≫ (Scheme.Modules.pullback g).mapIso i⟩
  rw [e]

variable [GrpObj X] [GrpObj Y] (φ : X ⟶ Y) [IsMonHom φ] (j : Y ⟶ H.parameter)

theorem zero_fibre (a d : A) :
    Q.pullClass P (prod.lift (𝟙 X) (1 : X ⟶ X)).left
      (translationFamily P Q a - P.pullClass Q (q).left d) = 0 := by
  rw [translationFamily,map_sub,map_sub,← P.pull_comp Q P,← P.pull_comp Q P,
    ← P.pull_comp Q P,← Over.comp_left,← Over.comp_left,← Over.comp_left,
    comp_mul,prod.lift_fst,prod.lift_snd,_root_.mul_one,sub_self,P.at_one P,sub_zero]

theorem normalized_frame (a d : A)
    (i : (Scheme.Modules.pullback (prod.map (𝟙 X) (φ ≫ j)).left).obj H.bundle ≅
      Q.rep (translationFamily P Q a - P.pullClass Q (q).left d))
    (u t : Z ⟶ X) (ht : t ≫ φ = 1) :
    ∃ s, LocalFrameMap.FrameOn ((Scheme.Modules.pullback (prod.lift u t).left).obj
      (Q.rep (translationFamily P Q a - P.pullClass Q (q).left d))) ⊤ s := by
  let o := prod.lift (𝟙 X) (1 : X ⟶ X)
  let m := prod.map (𝟙 X) (φ ≫ j)
  have eq : prod.lift u t ≫ m = (u ≫ o) ≫ m := by
    apply prod.hom_ext
    · simp [m,o]
    simp [m,o,comp_one,← Category.assoc t,ht]
  obtain ⟨e⟩ := same_pullback (prod.lift u t).left (u ≫ o).left m.left
    (congrArg Over.Hom.left eq) i
  have baseIso := ((Q.pull_iff P _ _ _).mp (zero_fibre P Q a d)).some
  have iso := e ≪≫ (Scheme.Modules.pullbackComp u.left o.left).symm.app _ ≪≫
    (Scheme.Modules.pullback u.left).mapIso baseIso
  obtain ⟨s,hs⟩ := P.unit_section
  exact ⟨_,frame_iso iso.symm (inverseImage_frame u.left hs)⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
