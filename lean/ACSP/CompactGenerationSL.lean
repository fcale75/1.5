import ACSP.CocompactFactor
import ACSP.SphericalMovement
import ACSP.SpecialPerfect
import ACSP.SplitParameters
import ACSP.IntegralGL
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Compact generation and normal subgroups of a split norm-one factor -/
namespace ACSP.Sp.Line
open Matrix Topology Filter
noncomputable section
variable {P : Type} [NontriviallyNormedField P] {O : Subring P}

theorem axis_unbounded (D : Set (SL P)) (cp : IsCompact D) : ∃ g, g ∉ D := by
  by_contra! h
  let f (g : SL P) := g.val 0 1
  have cf : Continuous f := continuous_subtype_val.matrix_elem _ _
  have all : Set.univ ⊆ f '' D := fun x _ => ⟨n x,h _,rfl⟩
  exact noncompact_univ P ((cp.image cf).of_isClosed_subset isClosed_univ all)

theorem axis_normal [CharZero P] : CentralOrFull (SL P) := by
  have : Group.IsPerfect (SL P) := SplitSL.perfect
  have : IsSimpleGroup (SL P ⧸ Subgroup.center (SL P)) := OddDivision.axis_simple
  intro N norm
  by_cases h : N ≤ Subgroup.center (SL P)
  · exact .inl h
  obtain ⟨x,hx,nc⟩ := Set.not_subset.mp (show ¬ (N : Set (SL P)) ⊆ _ from h)
  have z := OddDivision.trivial_of_noncentral (QuotientGroup.mk' N) x nc
    ((QuotientGroup.eq_one_iff _).mpr hx)
  exact .inr (top_unique fun y _ => (QuotientGroup.eq_one_iff _).mp (z y))

theorem axis_open (op : IsOpen (O : Set P)) :
    IsOpen (integralMatrices O : Set (SL P)) := by
  have e : (integralMatrices O : Set (SL P)) =
      ⋂ i, ⋂ j, {g : SL P | g.val i j ∈ O} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    rfl
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    op.preimage (continuous_subtype_val.matrix_elem _ _)

theorem axis_compact (O : Subring P) [CompactSpace O] :
    IsCompact (integralMatrices O : Set (SL P)) := by
  have emb : IsClosedEmbedding (fun g : SL P => g.val) :=
    (isClosed_eq (continuous_id.matrix_det (n := Fin 2) (R := P))
      continuous_const).isClosedEmbedding_subtypeVal
  have e : (integralMatrices O : Set (SL P)) =
      (fun g : SL P => g.val) ⁻¹' (integralRing O : Set (Binary P)) :=
    Set.ext fun _ => mem_integralRing.symm
  rw [e]
  exact emb.isCompact_preimage (compact_ring O)

theorem axis_generators [CompactSpace O] (op : IsOpen (O : Set P))
    (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O) (π : Pˣ) (small : ‖π.val‖ < 1) (int : π.val ∈ O) :
    ∃ S : Set (SL P), IsCompact S ∧ Subgroup.closure S = ⊤ := by
  let f : P → SL P := fun x => n (π.inv*x)
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_const.mul continuous_id
  have large (r : P) : ∃ m : ℕ, (π.val^2)^m*r ∈ O := by
    have lim : Tendsto (fun m : ℕ => (π.val^2)^m*r) atTop (𝓝 0) := by
      have h : ‖π.val^2‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) small (by decide)
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const r
    exact (lim.eventually (op.mem_nhds O.zero_mem)).exists
  have cp := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace O)).image cf
  exact ⟨_,(axis_compact O).union cp,generate_step π val int large _
    (fun _ h => Subgroup.subset_closure (.inl h))
    (fun r hr => Subgroup.subset_closure (.inr ⟨r,hr,rfl⟩))⟩

theorem axis_full [CharZero P] [CompactSpace O] (op : IsOpen (O : Set P))
    (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O) (π : Pˣ) (small : ‖π.val‖ < 1) (int : π.val ∈ O)
    {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (v : Detection.Factor (SL P) A) (inc : Continuous v.incl) (pr : Continuous v.proj)
    {H Γ : Subgroup A} (cl : IsClosed (H : Set A)) (sub : Γ ≤ H) (cc : ClassSet.CompactClasses Γ)
    (inj : Function.Injective (v.proj.comp Γ.subtype)) (dense : DenseRange (v.proj.comp Γ.subtype))
    (unbounded : ∀ D : Set A, IsCompact D → ∃ h ∈ H, v.proj h = 1 ∧ h ∉ D) :
    ∀ x, v.incl x ∈ H := by
  have : Finite (Subgroup.center (SL P)) :=
    Finite.of_equiv _ (SpecialLinearGroup.center_equiv_rootsOfUnity'
      (R := P) (0 : Fin 2)).toEquiv.symm
  obtain ⟨S,cs,gen⟩ := axis_generators op val π small int
  have ne : integralMatrices O ≠ ⊤ := by
    obtain ⟨g,hg⟩ := axis_unbounded _ (axis_compact O)
    intro e
    rw [e] at hg
    exact hg (Subgroup.mem_top g)
  exact v.full_of_unbounded inc pr cl sub cc inj dense unbounded axis_normal
    ⟨integralMatrices O,axis_open op⟩ (axis_compact O) ne S cs gen

end
end ACSP.Sp.Line
