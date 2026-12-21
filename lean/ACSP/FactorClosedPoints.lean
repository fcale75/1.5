import ACSP.ProperPointMaps

/-! # Factoring through a closed subscheme by testing geometric points -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 1800000

theorem factor_on_points [IsProper X.hom] [IsReduced X.left]
    (f : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion j.left]
    (h : ∀ x : pt ⟶ X, ∃ y : pt ⟶ Y, x ≫ f = y ≫ j) :
    ∃ g : X ⟶ Y, g ≫ j = f := by
  let a := pullback.fst f.left j.left
  let b := pullback.snd f.left j.left
  let T := Over.mk (a ≫ X.hom)
  let p : T ⟶ X := Over.homMk a rfl
  have : IsClosedImmersion a := by unfold a; infer_instance
  have : IsProper T.hom := inferInstanceAs (IsProper (a ≫ X.hom))
  have : Surjective a := by
    apply proper_surjective p
    intro x
    obtain ⟨y,e⟩ := h x
    have eq : x.left ≫ f.left = y.left ≫ j.left := congrArg Over.Hom.left e
    let t := pullback.lift x.left y.left eq
    have ht : t ≫ a = x.left := pullback.lift_fst _ _ _
    refine ⟨Over.homMk t (show t ≫ a ≫ X.hom = _ by rw [← Category.assoc,ht,Over.w]),?_⟩
    ext1
    exact ht
  have := isIso_of_isClosedImmersion_of_surjective a
  have eq : (inv a ≫ b) ≫ j.left = f.left := by
    have e : a ≫ f.left = b ≫ j.left := pullback.condition
    rw [Category.assoc,← e,IsIso.inv_hom_id_assoc]
  refine ⟨Over.homMk (inv a ≫ b) ?_,?_⟩
  · rw [← Over.w j,← Category.assoc,eq,Over.w]
  ext1
  exact eq

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
