import ACSP.WeilCore

/-!
# A simple submodule of a sum of local Weil models

In Lemma 4.7 the multiplicity spaces need not be finite-dimensional.
Take a nonzero vector with minimal finite coordinate support. On its
cyclic span, projection to any one of these coordinates is injective.
This reduces the assertion to the essential submodule of one model.
-/

namespace ACSP.Weil
open Axis Generation Filter Topology
variable {k G Y V I C : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
    {ρ : G →* V ≃ₗ[k] V} {ω : C → G →* Y ≃ₗ[k] Y}

/-- Choose a basis in each multiplicity space. Every individual vector
has finitely many nonzero scalar components in these bases. -/
structure Coordinates (I : Type*) (ρ : G →* V ≃ₗ[k] V) (ω : C → G →* Y ≃ₗ[k] Y) where
  parameter : I → C
  p : I → V →ₗ[k] Y
  equiv : ∀ i g x, p i (ρ g x) = ω (parameter i) g (p i x)
  finite : ∀ x, (Function.support (fun i => p i x)).Finite
  detect : ∀ x, x ≠ 0 → ∃ i, p i x ≠ 0

variable (D : Coordinates I ρ ω)

theorem Coordinates.single (W : Submodule k V) (nz : W ≠ ⊥) (stable : Stable ρ W) :
    ∃ (Z : Submodule k V) (i : I), Z ≤ W ∧ Stable ρ Z ∧
      Function.Injective ((D.p i).comp Z.subtype) ∧ ((D.p i).comp Z.subtype).range ≠ ⊥ := by
  classical
  let supported (s : Finset I) (x : V) := ∀ i, i ∉ s → D.p i x = 0
  let small (n : ℕ) := ∃ (s : Finset I) (x : V), s.card = n ∧ x ∈ W ∧ x ≠ 0 ∧ supported s x
  have has : ∃ n, small n := by
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    refine ⟨_,(D.finite x).toFinset,x,rfl,hx,nx,fun i hi => ?_⟩
    exact by_contra fun ne => hi ((D.finite x).mem_toFinset.mpr ne)
  obtain ⟨s,x,card,hx,nx,sx⟩ := Nat.find_spec has
  obtain ⟨i,hi⟩ := D.detect x nx
  have mem : i ∈ s := by_contra fun out => hi (sx i out)
  let Z := Submodule.span k (Set.range (fun g => ρ g x))
  have sub : Z ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact stable g x hx
  have span (y : V) (hy : y ∈ Z) : supported s y := by
    intro j out
    have le : Z ≤ (D.p j).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,D.equiv,sx _ out,map_zero]
    exact le hy
  refine ⟨Z,i,sub,orbit_stable ρ x,?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y e
    apply Subtype.ext
    change D.p i y.val = 0 at e
    change y.val = 0
    by_contra ny
    have smaller : small (s.erase i).card := by
      refine ⟨s.erase i,y.val,rfl,sub y.property,ny,fun j out => ?_⟩
      by_cases h : j = i
      · exact h.symm ▸ e
      · exact span _ y.property j (fun hj => out (Finset.mem_erase_of_ne_of_mem h hj))
    exact (Finset.card_erase_lt_of_mem mem).not_ge (card.symm ▸ Nat.find_min' has smaller)
  · have xm : x ∈ Z := Submodule.subset_span ⟨1,by simp⟩
    exact (Submodule.ne_bot_iff _).mpr ⟨D.p i x,⟨⟨x,xm⟩,rfl⟩,hi⟩

variable {P X : Type*} [Field P] [AddCommGroup X] [Module P X] [TopologicalSpace X]
    [CharP k 2] [NeBot (𝓝[≠] (0 : X))]

include D in
theorem Coordinates.copies (M : ∀ c, Model P X (ω c))
    (W : Submodule k V) (nz : W ≠ ⊥) (stable : Stable ρ W) :
    ∃ c, ∃ j : Core k X →ₗ[k] V, Function.Injective j ∧
      (∀ g f, j ((M c).coreAction g f) = ρ g (j f)) ∧ ∀ f, j f ∈ W := by
  obtain ⟨Z,i,sub,hZ,inj,nonzero⟩ := D.single W nz stable
  let c := D.parameter i
  let l := (D.p i).comp Z.subtype
  have h : Stable (ω c) l.range := by
    rintro g _ ⟨z,rfl⟩
    exact ⟨⟨_,hZ g _ z.property⟩,D.equiv i g z.val⟩
  let lift := (LinearEquiv.ofInjective l inj).symm.toLinearMap.comp
    ((M c).embed.codRestrict l.range ((M c).embed_mem l.range nonzero h))
  have eq (f : Core k X) : l (lift f) = (M c).embed f :=
    LinearEquiv.ofInjective_symm_apply l (h := inj) _
  refine ⟨c,Z.subtype.comp lift,?_,?_,fun f => sub (lift f).property⟩
  · intro a b e
    apply (M c).embed_injective
    rw [← eq,← eq]
    exact congrArg (D.p i) e
  · intro g f
    let z : Z := ⟨_,hZ g _ (lift f).property⟩
    have e : l z = ω c g (l (lift f)) := D.equiv i g _
    have same : lift ((M c).coreAction g f) = z := by
      apply inj
      change l _ = l _
      rw [eq,e,eq,(M c).embed_equivariant]
    exact congrArg Subtype.val same

end ACSP.Weil
