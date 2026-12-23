import ACSP.GeometricIndexConstruction

/-! # The class of the fibre of the universal family at a translate -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
variable {k A B : Type} [Field k] [AddCommGroup A] [AddCommGroup B]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    (P : PicardSystem X.left A) (Q : PicardSystem (X ⨯ X).left B)
    (H : Poincare X)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "incl" y => prod.lift (𝟙 X) (toBase X ≫ y)

omit [GrpObj X] in
theorem classifying_fibre (b : B) (j : X ⟶ H.parameter)
    (h : Classifies H.bundle P Q b j) (x : pt ⟶ X) :
    Nonempty ((Scheme.Modules.pullback (incl (x ≫ j)).left).obj H.bundle ≅
      P.rep (Q.pullClass P (incl x).left b)) := by
  obtain ⟨a,⟨i⟩⟩ := h
  let r := incl x
  let s := prod.map (𝟙 X) j
  have eq : r ≫ s = incl (x ≫ j) := by
    apply prod.hom_ext <;> simp [r,s]
  have z : Q.pullClass P r.left (P.pullClass Q (prod.snd : X ⨯ X ⟶ X).left a) = 0 := by
    rw [← P.pull_comp Q P,← Over.comp_left]
    unfold r
    rw [prod.lift_snd]
    exact P.constant P x a
  rw [← eq,Over.comp_left]
  let c := b - P.pullClass Q (prod.snd : X ⨯ X ⟶ X).left a
  have e : Q.pullClass P r.left c = Q.pullClass P (incl x).left b := by
    unfold c
    rw [map_sub,z,sub_zero]
  refine ⟨(Scheme.Modules.pullbackComp r.left s.left).symm.app H.bundle ≪≫
    (Scheme.Modules.pullback r.left).mapIso i ≪≫ Q.comparison P r.left c ≪≫ ?_⟩
  exact eqToIso (congrArg P.rep e)

/-- A principal polarization identifies the source with the identity
component of its Picard scheme, in particular a closed subscheme. -/
def principalClosed (D : AbelianInvariants k) : Prop :=
  ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem (X ⨯ X).left B)
    (H : Poincare X) (a : A), D.principal (X := X) (P.rep a) →
    ∀ j : X ⟶ H.parameter, Classifies H.bundle P Q (translationFamily P Q a) j →
      IsClosedImmersion j.left

end
end ACSP.Inversion.ProjectivePair.Cech
