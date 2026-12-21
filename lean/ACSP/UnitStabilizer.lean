import ACSP.IntegralCoefficients

/-! # Compact open subgroups in the units of a local algebra -/
namespace ACSP.Arithmetic.UnitStabilizer
open Topology
noncomputable section
variable {D : Type} [Monoid D] (U : Set D)

def preserves (a : Dˣ) : Prop := Set.MapsTo (fun x => a.val * x) U U

def subgroup : Subgroup Dˣ where
  carrier := {g | preserves U g ∧ preserves U g⁻¹}
  one_mem' := by simp [preserves,Set.MapsTo]
  mul_mem' := by
    intro g h a b
    rw [Set.mem_ofPred_eq,mul_inv_rev]
    exact ⟨fun x hx => by simp only [Units.val_mul,mul_assoc]; exact a.1 (b.1 hx),
      fun x hx => by simp only [Units.val_mul,mul_assoc]; exact b.2 (a.2 hx)⟩
  inv_mem' := by
    intro g hg
    rw [Set.mem_ofPred_eq,inv_inv]
    exact ⟨hg.2,hg.1⟩

variable (one : (1 : D) ∈ U)
include one in
theorem mem {g : Dˣ} (h : preserves U g) : g.val ∈ U := by
  simpa using h one

include one in
theorem integral_iff (mul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U) (g : Dˣ) :
    g ∈ subgroup U ↔ g.val ∈ U ∧ g.inv ∈ U :=
  ⟨fun h => ⟨mem U one h.1,mem U one h.2⟩,
    fun h => ⟨fun _ hy => mul _ h.1 _ hy,fun _ hy => mul _ h.2 _ hy⟩⟩

variable [TopologicalSpace D] [ContinuousMul D] (op : IsOpen U) (cp : IsCompact U)
include op cp in
theorem opened : IsOpen (subgroup U : Set Dˣ) := by
  have h : IsOpen {g : Dˣ | preserves U g} := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have ct : Continuous (fun z : Dˣ × D => z.1.val * z.2) :=
      (Units.continuous_val.comp continuous_fst).mul continuous_snd
    obtain ⟨A,W,oa,_,a,w,aw⟩ := generalized_tube_lemma (isCompact_singleton (x := g))
      cp (op.preimage ct) (by
        rintro ⟨k,x⟩ ⟨h,hx⟩
        change k = g at h
        subst k
        exact hg hx)
    exact Filter.mem_of_superset (oa.mem_nhds (a rfl))
      fun k hk x hx => aw (show (k,x) ∈ A ×ˢ W from ⟨hk,w hx⟩)
  exact h.inter (h.preimage continuous_inv)

def level (op : IsOpen U) (cp : IsCompact U) : OpenSubgroup Dˣ :=
  ⟨subgroup U,opened U op cp⟩

include one op cp in
theorem compact [T1Space D] : CompactSpace (level U op cp) := by
  apply isCompact_iff_compactSpace.mp
  have c := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (cp.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr cp))
  refine c.of_isClosed_subset (level U op cp).isClosed ?_
  intro g hg
  exact ⟨mem U one hg.1,mem U one hg.2⟩

end
end ACSP.Arithmetic.UnitStabilizer
