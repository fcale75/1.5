import ACSP.PrincipalConstituent

/-! # An abelian image on the elements of even valuation

An eigenline for this subgroup has at most two translates. In an
irreducible constituent they span the whole space.
-/
namespace ACSP.ClassSet
open Weil Generation Picard Module
noncomputable section
variable {G E k : Type} [Group G] [Field k] [IsAlgClosed k]
    [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    {π : G →* E ≃ₗ[k] E} {W : Submodule k E}

theorem two_cosets_bound (v : G →* Multiplicative ℤ) (st : Stable π W)
    (irr : ∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W)
    (comm : ∀ g h, Even (v g).toAdd → Even (v h).toAdd →
      ∀ y ∈ W, π g (π h y) = π h (π g y)) : finrank k W ≤ 2 := by
  classical
  by_cases bot : W = ⊥
  · subst W
    simp
  let H : Subgroup G := {
    carrier := {g | Even (v g).toAdd}
    one_mem' := by simp
    inv_mem' := by
      intro g hg
      change Even (v g⁻¹).toAdd
      rw [map_inv]
      exact Even.neg hg
    mul_mem' := by
      intro g h hg hh
      change Even (v (g*h)).toAdd
      rw [map_mul]
      exact Even.add hg hh }
  let τ := π.comp H.subtype
  let good (n : ℕ) := ∃ Z : Submodule k E, Z ≤ W ∧ Z ≠ ⊥ ∧ Stable τ Z ∧ finrank k Z = n
  have ex : ∃ n, good n := ⟨_,W,le_rfl,bot,fun g => st g.val,rfl⟩
  obtain ⟨Z,sub,ne,stable,dim⟩ := Nat.find_spec ex
  have simple (S : Submodule k E) (le : S ≤ Z) (inv : Stable τ S) (nz : S ≠ ⊥) : S = Z := by
    apply Submodule.eq_of_le_of_finrank_le le
    rw [dim]
    exact Nat.find_min' ex ⟨S,le.trans sub,nz,inv,rfl⟩
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have line (g : G) (hg : Even (v g).toAdd) : ∃ c : k, π g y = c • y := by
    obtain ⟨c,hc⟩ := scalar_on_submodule stable simple ne ⟨g,hg⟩
      (fun h z hz => comm _ _ hg h.property z (sub hz))
    exact ⟨c.val,hc y hy⟩
  obtain ⟨a,ha⟩ : ∃ a : G, ∀ g, ¬ Even (v g).toAdd → Even (v (a⁻¹*g)).toAdd := by
    by_cases h : ∃ g, ¬ Even (v g).toAdd
    · obtain ⟨a,ha⟩ := h
      refine ⟨a,fun g hg => ?_⟩
      rw [map_mul,map_inv]
      change Even (-(v a).toAdd + (v g).toAdd)
      simp only [Int.even_iff] at ha hg ⊢
      omega
    exact ⟨1,fun g hg => (h ⟨g,hg⟩).elim⟩
  have full : cyclic π y = W := by
    apply irr _ _ (orbit_stable π y) ((Submodule.ne_bot_iff _).mpr ⟨y,(generator π y).property,ny⟩)
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact st g _ (sub hy)
  let b : Bool → E := fun i => if i then π a y else y
  have bound : W ≤ Submodule.span k (Set.range b) := by
    rw [← full]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change π g y ∈ Submodule.span k (Set.range b)
    by_cases e : Even (v g).toAdd
    · obtain ⟨c,hc⟩ := line g e
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨false,rfl⟩)
    obtain ⟨c,hc⟩ := line _ (ha g e)
    have eq := congrArg (π a) hc
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left,map_smul] at eq
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨true,rfl⟩)
  exact (Submodule.finrank_mono bound).trans ((finrank_span_le_card _).trans (by
    rw [Set.toFinset_card]
    exact Fintype.card_range_le b))

end
end ACSP.ClassSet
