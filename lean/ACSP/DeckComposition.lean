import ACSP.DeckPullback

/-!
# Composition on sections of a pulled-back line bundle

A map is determined by its values on function multiples of the local
pulled-back generators. The coefficient functions compose contravariantly.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
open Scheme.Modules
noncomputable section
variable {X Y : Scheme.{0}} {f : Y ⟶ X} {t u : Y ⟶ Y} {M : X.Modules}

theorem frame_test (free : locallyFreeOne M)
    {a b : directImage M f ⟶ directImage M f}
    (eq : ∀ (U : X.Opens) (e : Γ(M,U)), FrameOn M U e → ∀ c : Γ(Y,f ⁻¹ᵁ U),
      a.app U (c • pullSection f M U e) = b.app U (c • pullSection f M U e)) : a = b := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  let I := {V : X.Opens // V ≤ U ∧ ∃ e : Γ(M,V), FrameOn M V e}
  have cover : U ≤ ⨆ i : I, i.val := by
    intro y hy
    obtain ⟨V,le,⟨_,fr⟩,mem⟩ := affine_frame free U y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V,le,fr⟩,mem⟩
  let P := directImage M f
  let F : TopCat.Sheaf Ab X := ⟨P.presheaf,P.isSheaf⟩
  apply F.eq_of_locally_eq' (fun i : I => i.val) U
    (fun i => homOfLE i.property.1) cover _ _
  intro i
  change res P i.property.1 (a.app U x) = res P i.property.1 (b.app U x)
  rw [← naturality,← naturality]
  obtain ⟨e,he⟩ := i.property.2
  obtain ⟨c,hc⟩ := (pull_generator f he).2 (res P i.property.1 x)
  change c • pullSection f M i.val e = res P i.property.1 x at hc
  exact (congrArg (a.app i.val) hc.symm).trans
    ((eq _ _ he c).trans (congrArg (b.app i.val) hc))

theorem deck_on_frame (h : t ≫ f = f) (U : X.Opens) (e : Γ(M,U)) (c : Γ(Y,f ⁻¹ᵁ U)) :
    (deckAct h M).app U (c • pullSection f M U e) = deckRing h U c • pullSection f M U e := by
  have fix : (deckAct h M).app U (pullSection f M U e) = pullSection f M U e :=
    congrArg (fun j : M ⟶ directImage M f => j.app U e) (deck_fixed h M)
  rw [deck_smul,fix]

theorem deck_comp (free : locallyFreeOne M) (h : t ≫ f = f) (k : u ≫ f = f) :
    deckAct k M ≫ deckAct h M = deckAct (t := t ≫ u) (by rw [Category.assoc,k,h]) M := by
  apply frame_test free
  intro U e _ c
  change (deckAct h M).app U ((deckAct k M).app U (c • pullSection f M U e)) = _
  rw [deck_on_frame,deck_on_frame,deck_on_frame,deckRing_comp]

theorem deck_id (free : locallyFreeOne M) : deckAct (Category.id_comp f) M = 𝟙 _ := by
  apply frame_test free
  intro U e _ c
  rw [deck_on_frame]
  have id : deckRing (Category.id_comp f) U c = c := by
    change Y.presheaf.map (𝟙 (.op (f ⁻¹ᵁ U))) c = c
    rw [Y.presheaf.map_id]
    rfl
  rw [id]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
