import ACSP.OpenExtension

/-!
# Maps between arithmetic completions

A rational homomorphism taking the lattice into a profinite subgroup
extends continuously. For inclusions of arithmetic groups this
gives the map of completions and its compatibility with projections.
-/
namespace ACSP.Arithmetic
open Topology Levels
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] (ρ : R →* G) (U : OpenSubgroup G)
    (cp : IsCompact (U : Set G))

include cp in
theorem extend_lattice {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [TotallyDisconnectedSpace H] (d : R →* H) (P : Subgroup H)
    (c : IsCompact (P : Set H)) (sub : ∀ x : lattice ρ U, d x.val ∈ P) :
    ∃ F : GroupOf ρ U →* H, Continuous F ∧ ∀ x, F (j ρ U x) = d x := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp c
  let g := (d.comp (lattice ρ U).subtype).codRestrict P sub
  let e := latticeEquiv ρ U cp
  let f := P.subtype.comp ((hatMap g).comp e.symm.toMonoidHom)
  have ct : Continuous f :=
    continuous_subtype_val.comp ((hatMap_continuous g).comp e.symm.continuous)
  refine extend_from_open (j ρ U) d (level ρ U) f (rational_dense _ _) (level_open ρ U) ct ?_
  intro x hx
  let r : lattice ρ U := ⟨x,hx⟩
  change (hatMap g (e.symm (atLattice ρ U r))).val = d x
  rw [← latticeEquiv_apply ρ U cp]
  unfold e
  rw [ContinuousMulEquiv.symm_apply_apply,hatMap_apply]
  rfl

variable {S A : Type} [Group S] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [TotallyDisconnectedSpace A] (σ : S →* A) (V : OpenSubgroup A)
    (cv : IsCompact (V : Set A)) {i : R →* S} {η : G →* A}

include cp cv in
theorem completion_map (ct : Continuous η) (eq : ∀ x, σ (i x) = η (ρ x))
    (levelMap : ∀ g ∈ U, η g ∈ V) :
    ∃ F : GroupOf ρ U →* GroupOf σ V, Continuous F ∧
      (∀ x, F (j ρ U x) = j σ V (i x)) ∧ ∀ y, p σ V (F y) = η (p ρ U y) := by
  let d := (j σ V).comp i
  have sub (x : lattice ρ U) : d x.val ∈ level σ V := by
    change σ (i x.val) ∈ V
    rw [eq]
    exact levelMap _ x.property
  obtain ⟨F,c,h⟩ := extend_lattice ρ U cp d (level σ V) (compact σ V cv) sub
  refine ⟨F,c,h,fun y => ?_⟩
  have a : Continuous (p σ V ∘ F) := (projection_continuous _ _).comp c
  have b : Continuous (η ∘ p ρ U) := ct.comp (projection_continuous _ _)
  refine congrFun ((rational_dense ρ (cosetAction ρ U)).equalizer a b ?_) y
  funext x
  change p σ V (F (j ρ U x)) = η (ρ x)
  rw [h]
  exact eq x

end
end ACSP.Arithmetic
