import ACSP.HurwitzCuspNormalForm

/-!
# A criterion for the cusp presentation

To establish injectivity it suffices to distinguish 288 rotations in
the image and read off the four horizontal and three vertical coordinates.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]
open scoped Classical

namespace Thirteen

theorem distinguish (f : Cusp →* G)
    (points : Fin 288 → G) (distinct : Function.Injective points)
    (realized : ∀ j, ∃ l ∈ Subgroup.closure rotationsSet, f l = points j) :
    Set.InjOn f (Subgroup.closure rotationsSet) := by
  have le : 288 ≤ (rotationForms.image f).card := by
    have e : (Finset.univ : Finset (Fin 288)).card ≤ (rotationForms.image f).card := by
      apply Finset.card_le_card_of_injOn points _ (distinct.injOn)
      intro j _
      obtain ⟨l,hl,hf⟩ := realized j
      exact Finset.mem_image.mpr ⟨l,rotation_forms hl,hf⟩
    simpa using e
  have inj := Finset.card_image_iff.mp
    (Nat.le_antisymm (Finset.card_image_le (s := rotationForms) (f := f))
      (rotation_bound.trans le))
  exact fun _ ha _ hb => inj (rotation_forms ha) (rotation_forms hb)

theorem faithful_of_coordinates (f : Cusp →* G)
    (points : Fin 288 → G) (distinct : Function.Injective points)
    (realized : ∀ j, ∃ l ∈ Subgroup.closure rotationsSet, f l = points j)
    (horizontal_zero : ∀ a b c d u v w, ∀ l ∈ Subgroup.closure rotationsSet,
      f (wordN a b c d u v w) * f l = 1 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (vertical_zero : ∀ u v w, ∀ l ∈ Subgroup.closure rotationsSet,
      f (vertex.p ^ (u : ℤ) * vertex.q ^ (v : ℤ) * vertex.k ^ (w : ℤ)) * f l = 1 →
        u = 0 ∧ v = 0 ∧ w = 0) :
    Function.Injective f := by
  apply (injective_iff_map_eq_one f).mpr
  intro g e
  obtain ⟨a,b,c,d,u,v,w,l,hl,rfl⟩ := cusp_form g
  rw [map_mul] at e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := horizontal_zero _ _ _ _ _ _ _ l hl e
  simp only [wordN,zpow_zero,one_mul] at e ⊢
  obtain ⟨rfl,rfl,rfl⟩ := vertical_zero _ _ _ l hl e
  simp only [zpow_zero,one_mul,map_one] at e ⊢
  exact distinguish f points distinct realized hl (Subgroup.one_mem _) (by rw [map_one,e])

end Thirteen

end
end ACSP.Hurwitz.Words
