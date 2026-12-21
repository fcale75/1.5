import ACSP.FiniteCharacterOrbits
import ACSP.ExtendLattice

/-! # An orbit criterion for the image of a stabilizer in the completion

Let S be the stabilizer of a point. If the orbit of each finite-index
normal subgroup contains a congruence neighborhood in the orbit of
the lattice, the full kernel lies in the closure of S.
See Prasad and Rapinchuk, Congruence subgroup problem, §5.2.
-/
namespace ACSP.Arithmetic
open Topology Kernel Detection
open scoped commutatorElement
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : R →* G) (U : OpenSubgroup G) (S : Subgroup R)

def OpenOrbit : Prop :=
  ∀ K : Subgroup (lattice ρ U), K.Normal → K.FiniteIndex →
    ∃ W : OpenSubgroup G, ∀ x : lattice ρ U, ρ x.val ∈ W →
      ∃ y ∈ K, y.val⁻¹ * x.val ∈ S

variable [T2Space G] [TotallyDisconnectedSpace G] (cp : IsCompact (U : Set G))

include cp in
omit [T2Space G] in
theorem OpenOrbit.kernel (h : OpenOrbit ρ U S) :
    (p ρ U).ker ≤ (S.map (j ρ U)).topologicalClosure := by
  intro x hx
  apply mem_closure_iff.mpr
  intro V op hv
  have near : IsOpen {a : GroupOf ρ U | a*x ∈ V} :=
    op.preimage (continuous_id.mul continuous_const)
  obtain ⟨A,oA,sub⟩ := Kernel.open_inside (level ρ U) (level_open ρ U) (compact ρ U cp)
    near (by simpa using hv)
  let K := A.comap ((j ρ U).comp (lattice ρ U).subtype)
  have : K.FiniteIndex := by
    apply finite_image_index _ _ oA _ (compact ρ U cp)
    exact fun r => ⟨_,r.property,1,A.one_mem,(mul_one _).symm⟩
  obtain ⟨W,w⟩ := h K.normalCore inferInstance inferInstance
  have ox : IsOpen {a : GroupOf ρ U | a*x⁻¹ ∈ A} :=
    oA.preimage (continuous_id.mul continuous_const)
  have nearOne := (U.isOpen.inter W.isOpen).preimage (projection_continuous ρ (cosetAction ρ U))
  obtain ⟨r,hr,hu,hw⟩ := (rational_dense ρ (cosetAction ρ U)).exists_mem_open
    (ox.inter nearOne) ⟨x,by simp,by
      change p ρ U x ∈ (U : Set G) ∩ (W : Set G)
      rw [MonoidHom.mem_ker.mp hx]
      exact ⟨U.one_mem,W.one_mem⟩⟩
  obtain ⟨y,hy,hit⟩ := w ⟨r,hu⟩ hw
  have hy' : j ρ U y.val ∈ A := K.normalCore_le hy
  refine ⟨_,?_,_,hit,rfl⟩
  have z : (j ρ U y.val)⁻¹ * ((j ρ U r) * x⁻¹) * x ∈ V :=
    sub (A.mul_mem (A.inv_mem hy') hr)
  simpa only [map_mul,map_inv,mul_assoc,inv_mul_cancel,mul_one] using z

include cp in
theorem OpenOrbit.commutes (h : OpenOrbit ρ U S) (t : R) (fix : ∀ g ∈ S, Commute g t) :
    j ρ U t ∈ Subgroup.centralizer ((p ρ U).ker : Set (GroupOf ρ U)) := by
  apply Subgroup.mem_centralizer_iff.mpr
  intro x hx
  apply closure_minimal _ (isClosed_eq (continuous_id.mul (continuous_const (y := j ρ U t)))
    (continuous_const.mul continuous_id)) (h.kernel ρ U S cp hx)
  rintro _ ⟨g,hg,rfl⟩
  exact (fix g hg).map (j ρ U)

end
end ACSP.Arithmetic
