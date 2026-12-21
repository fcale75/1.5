import ACSP.ProperProjection
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Finite orbits of the arithmetic subgroup

Let Γ be the preimage of a compact open U in the finite adeles.
The intersection of U with any conjugate has finite index in U.
It follows that Γ acts with finite orbits on the cosets of each
finite-index subgroup of Γ in the rational group.
-/
namespace ACSP.Arithmetic
open Subgroup Set
variable {R G : Type*} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : R →* G) (U : OpenSubgroup G)

abbrev lattice := U.toSubgroup.comap ρ

theorem compact_conjugate (cp : IsCompact (U : Set G)) (g : G) :
    IsFiniteRelIndex (U.toSubgroup.comap (MulAut.conj g).toMonoidHom) U.toSubgroup := by
  rw [isFiniteRelIndex_iff_finiteIndex,finiteIndex_iff_finite_quotient]
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp cp
  apply Subgroup.quotient_finite_of_isOpen
  have c : Continuous (fun x : U.toSubgroup => g * x.val * g⁻¹) :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  exact U.isOpen.preimage c

theorem lattice_conjugate (cp : IsCompact (U : Set G)) (r : R) :
    IsFiniteRelIndex ((lattice ρ U).comap (MulAut.conj r).toMonoidHom) (lattice ρ U) := by
  have h := (compact_conjugate U cp (ρ r)).comap ρ
  have e : (lattice ρ U).comap (MulAut.conj r).toMonoidHom =
      (U.toSubgroup.comap (MulAut.conj (ρ r)).toMonoidHom).comap ρ := by
    ext x
    change ρ (r * x * r⁻¹) ∈ U ↔ ρ r * ρ x * (ρ r)⁻¹ ∈ U
    rw [map_mul,map_mul,map_inv]
  rw [e]
  exact h

omit [IsTopologicalGroup G] in
theorem coset_stabilizer (N : Subgroup R) (r : R) :
    MulAction.stabilizer (lattice ρ U) (QuotientGroup.mk r : R ⧸ N) =
      (N.comap (MulAut.conj r⁻¹).toMonoidHom).subgroupOf (lattice ρ U) := by
  ext g
  rw [MulAction.mem_stabilizer_iff,eq_comm]
  change (QuotientGroup.mk r : R ⧸ N) = QuotientGroup.mk (g.val * r) ↔
      r⁻¹ * g.val * (r⁻¹)⁻¹ ∈ N
  rw [QuotientGroup.eq,inv_inv,mul_assoc]

theorem finite_orbit (cp : IsCompact (U : Set G)) (N : Subgroup (lattice ρ U))
    [N.FiniteIndex] (y : R ⧸ N.map (lattice ρ U).subtype) :
    (MulAction.orbit (lattice ρ U) y).Finite := by
  obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective y
  have h : IsFiniteRelIndex (N.map (lattice ρ U).subtype) (lattice ρ U) := by
    rw [isFiniteRelIndex_iff_finiteIndex,subgroupOf,Subgroup.comap_map_eq_self_of_injective
      (lattice ρ U).subtype_injective]
    infer_instance
  have e := (h.comap (MulAut.conj r⁻¹).toMonoidHom).trans (lattice_conjugate ρ U cp r⁻¹)
  have idx : (MulAction.stabilizer (lattice ρ U)
      (QuotientGroup.mk r : R ⧸ N.map (lattice ρ U).subtype)).FiniteIndex := by
    rw [coset_stabilizer]
    exact isFiniteRelIndex_iff_finiteIndex.mp e
  exact Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (lattice ρ U) _).symm

end ACSP.Arithmetic
