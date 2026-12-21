import ACSP.FactorProduct

/-!
# Transport of the special linear inclusions

The local isomorphism is determined by equality of the two images.
For a product it suffices that each conjugated local group is in
the image of the inclusion of the adelic subgroup.
-/
namespace ACSP.Detection
open Topology
noncomputable section

variable {H G C L : Type*} [Group H] [Group G] [Group C] [Group L]

theorem lift_inclusion (η : C →* G) (inj : Function.Injective η)
    (f : H →* G) (inside : ∀ x, f x ∈ η.range) :
    ∃ σ : H →* C, ∀ x, η (σ x) = f x := by
  choose s e using inside
  refine ⟨⟨⟨s,inj ?_⟩,fun a b => inj ?_⟩,e⟩
  · rw [e,map_one,map_one]
  · rw [e,map_mul,map_mul,e,e]

theorem match_inclusion (η : C →* G) (inj : Function.Injective η)
    (f : H →* G) (hf : Function.Injective f) (same : f.range = η.range) :
    ∃ σ : H ≃* C, ∀ x, η (σ x) = f x := by
  obtain ⟨σ,eq⟩ := lift_inclusion η inj f (by rw [← same]; exact fun x => ⟨x,rfl⟩)
  refine ⟨MulEquiv.ofBijective σ ⟨?_,?_⟩,eq⟩
  · intro x y h
    apply hf
    rw [← eq,← eq,h]
  intro c
  have h : η c ∈ f.range := by rw [same]; exact ⟨c,rfl⟩
  obtain ⟨x,hx⟩ := h
  exact ⟨x,inj ((eq x).trans hx)⟩

theorem conjugate_range (j : L →* G) (i : H →* L) (a : L)
    (S : Subgroup L) (test : ∀ x, a*x*a⁻¹ ∈ S ↔ x ∈ i.range) :
    (transport (j a) (j.comp i)).range = S.map j := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨a * i x * a⁻¹,(test _).mpr ⟨x,rfl⟩,by rw [map_mul,map_mul,map_inv]; rfl⟩
  rintro ⟨y,hy,rfl⟩
  have h : a⁻¹*y*a ∈ i.range := (test _).mp (by simpa [mul_assoc] using hy)
  obtain ⟨x,hx⟩ := h
  refine ⟨x,?_⟩
  change j a * j (i x) * (j a)⁻¹ = _
  rw [hx,map_mul,map_mul,map_inv]
  group

theorem conjugate_equiv (j : L →* G) (inj : Function.Injective j)
    (i : H →* L) (hi : Function.Injective i) (a : L)
    (S : Subgroup L) (test : ∀ x, a*x*a⁻¹ ∈ S ↔ x ∈ i.range)
    (η : C →* G) (he : Function.Injective η) (range : η.range = S.map j) :
    ∃ σ : H ≃* C, ∀ x, η (σ x) = j a * j (i x) * (j a)⁻¹ :=
  match_inclusion η he (transport (j a) (j.comp i))
    ((MulAut.conj (j a)).injective.comp (inj.comp hi))
    ((conjugate_range j i a S test).trans range.symm)

end
end ACSP.Detection
