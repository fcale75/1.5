import ACSP.GroupAffinePair

/-! # An invariant affine cover without a projective embedding -/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
noncomputable section

structure AffinePairs (X : Scheme.{0}) : Prop where
  separated : X.IsSeparated
  common : commonAffine X

namespace AffinePairs
variable {X : Scheme.{0}} (j : AffinePairs X) (s : X ⟶ X) (inv : s ≫ s = 𝟙 X)

theorem groupScheme {k : Type} [Field k] [IsAlgClosed k]
    (Z : Over (Spec (CommRingCat.of k))) [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left] : AffinePairs Z.left := by
  refine ⟨?_,group_commonAffine (X := Z)⟩
  rw [Scheme.isSeparated_iff,← terminal.comp_from Z.hom]
  infer_instance

theorem closed {Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] (h : AffinePairs X) :
    AffinePairs Y := by
  have := h.separated
  refine ⟨?_,h.common.pullback i⟩
  rw [Scheme.isSeparated_iff,← terminal.comp_from i]
  infer_instance

include j inv in
theorem invariant {x : X} {T : X.Opens} (hx : x ∈ T) (hs : s x ∈ T) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ T ∧ ∀ z, s z ∈ W ↔ z ∈ W := by
  have := j.separated
  let _ : IsIso s := ⟨s,inv,inv⟩
  obtain ⟨U,aff,hx',hs',le⟩ := j.common.shrink hx hs
  refine ⟨U ⊓ s ⁻¹ᵁ U,aff.inf (aff.preimage s),⟨hx',hs'⟩,inf_le_left.trans le,fun z => ?_⟩
  change s z ∈ U ∧ s (s z) ∈ U ↔ z ∈ U ∧ s z ∈ U
  rw [← Scheme.Hom.comp_apply,inv]
  exact and_comm

variable [CompactSpace X] {o : X}

include j inv in
theorem atlas (closed : IsClosed ({o} : Set X)) (fix : s o = o)
    {T : X.Opens} (inside : o ∈ T) :
    ∃ D : Atlas X s o, D.U o ≤ T := by
  classical
  have local_open (x : X) :
      ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ (∀ z, s z ∈ W ↔ z ∈ W) ∧
        (o ∈ W ↔ x = o) ∧ (x = o → W ≤ T) := by
    by_cases eq : x = o
    · subst x
      obtain ⟨W,hW,ho,le,stable⟩ := invariant j s inv inside (by rwa [fix])
      exact ⟨W,hW,ho,stable,iff_of_true ho rfl,fun _ => le⟩
    let D : X.Opens := ⟨{o}ᶜ,closed.isOpen_compl⟩
    have hs : s x ∈ D := by
      change s x ≠ o
      intro e
      apply eq
      have h : s (s x) = x := by rw [← Scheme.Hom.comp_apply,inv]; rfl
      rwa [e,fix,eq_comm] at h
    obtain ⟨W,hW,hx,le,stable⟩ := invariant j s inv (show x ∈ D from eq) hs
    exact ⟨W,hW,hx,stable,iff_of_false (fun h => le h rfl) eq,fun e => (eq e).elim⟩
  choose U aff mem stable unique sub using local_open
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun i => (U i : Set X))
    (fun i => (U i).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  have cover (x : X) : ∃ i ∈ I, x ∈ U i :=
    by
      obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
      exact ⟨i,hi,hx⟩
  obtain ⟨i,hi,ho⟩ := cover o
  exact ⟨⟨U,I,(unique i).mp ho ▸ hi,cover,aff,stable,unique⟩,sub o rfl⟩

end AffinePairs
end
end ACSP.Inversion.ProjectivePair

