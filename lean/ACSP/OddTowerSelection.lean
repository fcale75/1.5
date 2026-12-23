import ACSP.OnePrime

/-! # Choosing an auxiliary place while retaining a prescribed subspace

Only the individual local factors need to preserve the subspace.
The adelic span at the end meets it in a nonzero vector. -/
namespace ACSP.Frequency
variable {G k V I : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) (D : Places k G I)

theorem one_prime_meeting (S : Finset I) (Z : Submodule k V)
    (inv : ∀ i, ∀ g ∈ D.P i, ∀ y ∈ Z, ρ g y ∈ Z) (v : V) (nz : v ≠ 0) (mem : v ∈ Z)
    (finite : ∀ i ∈ S, ∀ χ, D.high i χ → ∀ x : V,
      FiniteOrbit ((ρ.comp (D.N i).subtype).comp (D.level i χ).subtype)
        (χ.comp (D.level i χ).subtype) x)
    (excluded : ∀ x : V, (∀ i ∈ S, Selected ρ D i x) → x = 0) :
    ∃ i ∈ S, ∃ W : Submodule k V, (∃ y ∈ W, y ∈ Z ∧ y ≠ 0) ∧ (∀ g x, x ∈ W → ρ g x ∈ W) ∧
      ∀ y ∈ W, ∀ χ, D.high i χ → ¬ Occurs (ρ.comp (D.N i).subtype) χ y := by
  classical
  by_contra fail
  have step (i : I) (hi : i ∈ S) (x : V) (nx : x ≠ 0) (zx : x ∈ Z) :
      ∃ (a : D.P i) (χ : D.N i →* kˣ), D.high i χ ∧
        Occurs (ρ.comp (D.N i).subtype) χ (ρ a.val x) := by
    let W := Submodule.span k (Set.range (fun g => ρ g x))
    have wx : x ∈ W := Submodule.subset_span ⟨1,by simp⟩

    by_contra no
    apply fail
    refine ⟨i,hi,W,⟨x,wx,zx,nx⟩,Generation.orbit_stable ρ x,?_⟩
    intro y hy χ high occ
    obtain ⟨a,e⟩ := local_translate ρ (D.P i) (D.N i) (D.split i) hy χ occ
    exact no ⟨a,χ,high,e⟩
  have build (T : Finset I) (sub : T ⊆ S) : ∃ x : V, x ≠ 0 ∧ x ∈ Z ∧
      ∀ i ∈ T, Selected ρ D i x := by
    induction T using Finset.induction_on with
    | empty => exact ⟨v,nz,mem,by simp⟩
    | @insert i T out ih =>
      have hi := sub (Finset.mem_insert_self i T)
      obtain ⟨x,nx,zx,hx⟩ := ih ((Finset.subset_insert i T).trans sub)
      obtain ⟨a,χ,hc,occ⟩ := step i hi x nx zx
      obtain ⟨y,ny,ey,span⟩ := project _ _ (D.level i χ).subtype occ (finite i hi χ hc _)
      have zy : y ∈ Z := by
        refine (Submodule.span_le.mpr ?_ : Submodule.span k _ ≤ Z) span
        rintro _ ⟨h,rfl⟩
        exact inv i _ (D.sub i h.val.property) _ (inv i _ a.property x zx)
      refine ⟨y,ny,zy,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact ⟨χ,hc,ey⟩
      · have ne : i ≠ j := fun e => out (e.symm ▸ mem)
        exact preserved ρ D ne a χ span (hx j mem)
  obtain ⟨x,nx,_,all⟩ := build S (Finset.Subset.refl S)
  exact nx (excluded x all)

end ACSP.Frequency

