import ACSP.ProjectivePairOpen
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# A finite invariant affine cover with the origin in just one member

The open at the origin may be chosen inside a specified trivializing
open. All other opens avoid the origin, so every multiple intersection
of distinct members avoids it as well.
-/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
noncomputable section
universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {X : Scheme.{u}}
    (j : X ⟶ Proj 𝒜) [IsClosedImmersion j] (s : X ⟶ X) (inv : s ≫ s = 𝟙 X)

include j in
theorem affine_pair {U : X.Opens} {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ y ∈ W ∧ W ≤ U := by
  let T : (Proj 𝒜).Opens := ⟨(j '' (U : Set X)ᶜ)ᶜ,
    (j.isClosedEmbedding.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  have mem (z : X) : j z ∈ T ↔ z ∈ U := by
    change j z ∉ j '' (U : Set X)ᶜ ↔ z ∈ (U : Set X)
    constructor
    · exact fun h => Classical.byContradiction (fun hz => h ⟨z,hz,rfl⟩)
    · rintro hz ⟨y,hy,e⟩
      exact hy (j.isClosedEmbedding.injective e ▸ hz)
  obtain ⟨W,aff,mx,my,le⟩ := pair 𝒜 ((mem x).mpr hx) ((mem y).mpr hy)
  exact ⟨j ⁻¹ᵁ W,aff.preimage j,mx,my,fun z hz => (mem z).mp (le hz)⟩

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

include j inv in
theorem invariant_open {x : X} {T : X.Opens} (hx : x ∈ T) (hs : s x ∈ T) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ T ∧ ∀ z, s z ∈ W ↔ z ∈ W := by
  let _ : IsIso s := ⟨s,inv,inv⟩
  obtain ⟨U,aff,hx',hs',le⟩ := affine_pair j hx hs
  refine ⟨U ⊓ s ⁻¹ᵁ U,aff.inf (aff.preimage s),⟨hx',hs'⟩,inf_le_left.trans le,fun z => ?_⟩
  change s z ∈ U ∧ s (s z) ∈ U ↔ z ∈ U ∧ s z ∈ U
  rw [← Scheme.Hom.comp_apply,inv]
  exact and_comm

variable [CompactSpace X] {o : X}

include j inv in
theorem finite_cover (closed : IsClosed ({o} : Set X)) (fix : s o = o)
    {T : X.Opens} (inside : o ∈ T) :
    ∃ (U : X → X.Opens) (I : Finset X), o ∈ I ∧ U o ≤ T ∧
      (∀ x, ∃ i ∈ I, x ∈ U i) ∧
      (∀ i, IsAffineOpen (U i)) ∧ (∀ i z, s z ∈ U i ↔ z ∈ U i) ∧
      (∀ i, o ∈ U i ↔ i = o) := by
  classical
  have local_open (x : X) :
      ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ (∀ z, s z ∈ W ↔ z ∈ W) ∧
        (o ∈ W ↔ x = o) ∧ (x = o → W ≤ T) := by
    by_cases eq : x = o
    · subst x
      obtain ⟨W,hW,ho,le,stable⟩ := invariant_open j s inv inside (by rwa [fix])
      exact ⟨W,hW,ho,stable,iff_of_true ho rfl,fun _ => le⟩
    let D : X.Opens := ⟨{o}ᶜ,closed.isOpen_compl⟩
    have hs : s x ∈ D := by
      change s x ≠ o
      intro e
      apply eq
      have h : s (s x) = x := by rw [← Scheme.Hom.comp_apply,inv]; rfl
      rwa [e,fix,eq_comm] at h
    obtain ⟨W,hW,hx,le,stable⟩ := invariant_open j s inv (show x ∈ D from eq) hs
    exact ⟨W,hW,hx,stable,iff_of_false (fun h => le h rfl) eq,fun e => (eq e).elim⟩
  choose U aff mem stable unique sub using local_open
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun i => (U i : Set X))
    (fun i => (U i).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  have cover (x : X) : ∃ i ∈ I, x ∈ U i :=
    by
      obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
      exact ⟨i,hi,hx⟩
  obtain ⟨i,hi,ho⟩ := cover o
  exact ⟨U,I,(unique i).mp ho ▸ hi,sub o rfl,cover,aff,stable,unique⟩

end
end ACSP.Inversion.ProjectivePair
