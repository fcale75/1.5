import ACSP.BlockTorus

/-!
# Reduction to the first three coordinates

Use the actual closure of the plane, with the level induced from
the ambient group. Its rational points are parametrized by the
isometry group of the three-coordinate form. No identification
between abstract arithmetic completions is assumed.
-/
namespace ACSP.Arithmetic
open Sp Topology Detection Kernel Hermitian Hermitian.QuaternionModel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D J G : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Fintype J] [DecidableEq J] {d : Fin 3 ⊕ J → Fˣ}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : (B.hermitian d).group →* G) (U : OpenSubgroup G)

abbrev planeGroup := adelic ρ (B.block d).range
abbrev planeLevel := sublevel ρ (B.block d).range U

def planeDiagonal : (B.hermitian (d ∘ Sum.inl)).group →* planeGroup ρ :=
  (diagonal ρ (B.block d).range).comp (B.block d).rangeRestrict

omit [DecidableEq J] in
theorem plane_dense : DenseRange (planeDiagonal ρ) := by
  intro y
  refine closure_mono ?_ (diagonal_dense ρ (B.block d).range y)
  rintro _ ⟨x,rfl⟩
  obtain ⟨g,rfl⟩ := (B.block d).rangeRestrict_surjective x
  exact ⟨g,rfl⟩

variable [TotallyDisconnectedSpace G] [T2Space G] (cp : IsCompact (U : Set G))

omit [DecidableEq J] in
include cp in
theorem plane_map :
    ∃ φ : GroupOf (planeDiagonal ρ) (planeLevel ρ U) →* GroupOf ρ U, Continuous φ ∧
      (∀ g, φ (j (planeDiagonal ρ) (planeLevel ρ U) g) = j ρ U (B.block d g)) ∧
      ∀ y, p ρ U (φ y) = (p (planeDiagonal ρ) (planeLevel ρ U) y).val :=
  completion_map (planeDiagonal ρ) (planeLevel ρ U) (sublevel_compact _ _ _ cp)
    ρ U cp (i := B.block d) (η := (planeGroup ρ).subtype)
    continuous_subtype_val (fun _ => rfl) (fun _ h => h)

variable {n : ℕ} [Fact n.Prime]

/-- The local projection, centrality, and strong approximation for the plane. -/
structure PlanePlace (ρ : (B.hermitian d).group →* G) (U : OpenSubgroup G)
    (v : Place B ℚ_[n]) extends Factor (GroupSp (Fin 3 ⊕ J) ℚ_[n]) G where
  atRat : ∀ g, proj (ρ g) = v.splitMap d g
  emb : IsEmbedding incl
  ct : Continuous toFactor.part
  central : Centrality (p ρ U).ker (p ρ U) incl.range
  inside : (v.splitBlock d).range.map incl ≤ planeGroup ρ

variable [CharZero F] [CharZero D] {ρ U} {v : Place B ℚ_[n]}

set_option maxHeartbeats 1400000 in
theorem PlanePlace.invariant
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (positive : ∀ i, i ≠ Sum.inl 0 → d i = 1) (hd : B.definite) (norm : B.NormTheorem)
    (a : PlanePlace ρ U v)
    {k : Type} [Field k]
    (zero : ∀ x : X (GroupOf (planeDiagonal ρ) (planeLevel ρ U))
          (p (planeDiagonal ρ) (planeLevel ρ U)).ker k, x = 0) :
    ∀ x : X (GroupOf ρ U) (p ρ U).ker k, x = 0 := by
  have props := properties ρ U cp dense
  have onto := props.1
  have op := props.2.1
  have proper := props.2.2
  have := compact_kernel ρ U cp
  let φ := (plane_map ρ U cp).choose
  have cont : Continuous φ := (plane_map ρ U cp).choose_spec.1
  have rat := (plane_map ρ U cp).choose_spec.2.1
  have square := (plane_map ρ U cp).choose_spec.2.2
  have sur := (properties (planeDiagonal ρ) (planeLevel ρ U)
    (sublevel_compact _ _ _ cp) (plane_dense ρ)).1
  let w := a.toFactor
  let e := MonoidHom.ofInjective (v.block_embedding d).injective
  have project := v.project_block (ρ := ρ) (w := w) a.emb a.ct a.atRat
  let l := w.restrict e a.inside project
  have emb := w.restrict_embedding e a.inside project a.emb (v.block_embedding d)
  have pos := v.block_position (φ := φ) (p := p ρ U) (j := j ρ U) w positive hd norm
    v.padic_dense a.emb.continuous (a.emb.isInducing.continuous_iff.mpr a.ct) a.atRat
    (fun g => ⟨_,rat g⟩)
  have ht := v.block_torus (p := p ρ U) (j := j ρ U) w onto a.emb.continuous a.central a.atRat
  have ref := ht.1
  let t := ht.2.choose
  have torus := ht.2.choose_spec.1
  have inside := ht.2.choose_spec.2
  have h : p ρ U t ∈ ((planeGroup ρ).subtype.comp l.incl).range := by
    unfold l
    rw [w.restrict_image e a.inside project]
    exact inside
  exact Detection.invariant_of_plane (q := p (planeDiagonal ρ) (planeLevel ρ U))
    (p := p ρ U) (w := w) (v := w) (φ := φ) (j := j ρ U)
    (rational_dense ρ (cosetAction ρ U))
    proper op onto U.toSubgroup cp (U.isOpen.mem_nhds U.one_mem) ref torus a.ct cont
    (η := (planeGroup ρ).subtype) square sur l (w.restrict_part e a.inside project) emb
    h pos zero

set_option maxHeartbeats 1400000 in
theorem from_coordinates [Group.IsPerfect (B.hermitian d).group]
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (positive : ∀ i, i ≠ Sum.inl 0 → d i = 1) (hd : B.definite) (norm : B.NormTheorem)
    (a : PlanePlace ρ U v)
    (κ : (p ρ U).ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic (GroupOf ρ U) κ)
    (plane : ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      ∀ x : X (GroupOf (planeDiagonal ρ) (planeLevel ρ U))
          (p (planeDiagonal ρ) (planeLevel ρ U)).ker k, x = 0) :
    ∃ e : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2, ∀ a : (congruence ρ U cp).ker,
      e (Additive.ofMul (Kernel.q _ a)) = (κ (kernelEquiv ρ U cp a)).toAdd := by
  have := compact_kernel ρ U cp
  have := open_basis (p ρ U).ker
  have iso := iso_of_vanishing (j ρ U) (rational_dense ρ (cosetAction ρ U)) κ ck surj met
    (by
      intro ℓ hp
      obtain ⟨k,f,h,z⟩ := plane ℓ hp
      exact ⟨k,f,h,a.invariant cp dense positive hd norm z⟩)
  exact ⟨(abEquiv (kernelEquiv ρ U cp)).trans iso.choose,fun x => iso.choose_spec (kernelEquiv ρ U cp x)⟩

end
end ACSP.Arithmetic
