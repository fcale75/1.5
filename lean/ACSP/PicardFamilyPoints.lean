import ACSP.PicardParameterSlices
import ACSP.ProperAxisRigidity

/-! # Identifying a family in the Picard scheme by its geometric fibres

We use reducedness only for the parameter space X of the original family.
The resulting isomorphism up to a base twist can be pulled back to any scheme. -/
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

theorem Poincare.of_fibres [IsAlgClosed k] [IsProper X.hom]
    [AlgebraicGeometry.IsReduced X.left] [GrpObj X] (b : B) (g : X ⟶ H.parameter)
    (fibres : ∀ x : pt ⟶ X, Nonempty
      ((Scheme.Modules.pullback (prod.lift (𝟙 X) (toBase X ≫ x ≫ g)).left).obj H.bundle ≅
        P.rep (Q.pullClass P (incl x).left b))) :
    Classifies H.bundle P Q b g := by
  obtain ⟨f,hf,_⟩ := H.universal P Q b
  obtain ⟨c,hc⟩ := H.bundle_class P Q g
  have := H.sep
  have := H.lft
  have eq : f = g := by
    apply Rigidity.ext_on_points isOpen_univ dense_univ
    intro x _
    have same : Q.pullClass P (incl x).left b = Q.pullClass P (incl x).left c :=
      P.faithful _ _ ⟨(fibres x).some.symm ≪≫ (hc.point x).some⟩
    have e : prod.map (𝟙 X) (toBase X ≫ x) = p ≫ incl x := by
      apply prod.hom_ext
      · simp
      simp [← Category.assoc,comp_toBase]
    have s := hf.change_base P Q (toBase X ≫ x)
    have t := hc.change_base P Q (toBase X ≫ x)
    rw [e,Over.comp_left,Q.pull_comp P Q,Category.assoc] at s t
    rw [same] at s
    have id : x ≫ toBase X = 𝟙 pt := (comp_toBase x).trans (by ext1; rfl)
    simpa only [← Category.assoc,id,Category.id_comp] using
      congrArg (fun m => x ≫ m)
        ((H.universal P Q (P.pullClass Q (p).left (Q.pullClass P (incl x).left c))).unique s t)
  rwa [← eq]

variable [GrpObj X]
def translationFamily (a : A) : B :=
  P.pullClass Q (p * q).left a - P.pullClass Q (p).left a

theorem translation_fibre (a : A) (x : pt ⟶ X) :
    Q.pullClass P (incl x).left (translationFamily P Q a) =
      P.pullClass P (rightTranslate x).left a - a := by
  rw [translationFamily,map_sub,← P.pull_comp Q P,← P.pull_comp Q P,
    ← Over.comp_left,← Over.comp_left,comp_mul,prod.lift_fst,prod.lift_snd]
  exact congrArg _ (P.pull_id a)

theorem Poincare.translation [IsAlgClosed k] [IsProper X.hom]
    [AlgebraicGeometry.IsReduced X.left] (a : A) (φ : X ⟶ Y) (j : Y ⟶ H.parameter)
    (fibres : ∀ x : pt ⟶ X, Nonempty
      ((Scheme.Modules.pullback (prod.lift (𝟙 X) (toBase X ≫ (x ≫ φ) ≫ j)).left).obj H.bundle ≅
        P.rep (P.pullClass P (rightTranslate x).left a - a))) :
    Classifies H.bundle P Q (translationFamily P Q a) (φ ≫ j) := by
  apply H.of_fibres P Q
  intro x
  rw [translation_fibre,← Category.assoc x]
  exact fibres x

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
