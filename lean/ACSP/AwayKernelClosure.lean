import ACSP.CongruenceLevels

/-!
# Comparing the two arithmetic completions

Let D be a normal subgroup projecting onto H. To test membership in
its closure it suffices to consider open subgroups containing D. Each such subgroup cuts
out a subgroup of finite index on the lattice with H allowed. Thus
the kernel of passage to the arithmetic completion away from H lies in the closure of D.
-/
namespace ACSP.Arithmetic
open Topology Set
open scoped commutatorElement
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : R →* G) (U W : OpenSubgroup G) (H : Subgroup G) [H.Normal]
    [T2Space G] [TotallyDisconnectedSpace G] (cp : IsCompact (U : Set G))
    (cw : IsCompact (W : Set G)) (dense : DenseRange ρ)

omit [TotallyDisconnectedSpace G] in
include cp cw dense in
theorem away_kernel_contained
    (F : GroupOf ρ U →* GroupOf ((QuotientGroup.mk' H).comp ρ) (awayLevel W H))
    (ct : Continuous F)
    (eq : ∀ r, F (j ρ U r) = j ((QuotientGroup.mk' H).comp ρ) (awayLevel W H) r)
    (A : Subgroup (GroupOf ρ U)) (op : IsOpen (A : Set (GroupOf ρ U)))
    (full : H ≤ A.map (p ρ U)) : F.ker ≤ A := by
  let σ := (QuotientGroup.mk' H).comp ρ
  let V := awayLevel W H
  let K := A.comap ((j ρ U).comp (lattice σ V).subtype)
  have : K.FiniteIndex := by
    unfold K V σ
    rw [away_lattice]
    exact inverted_index ρ (p ρ U) (j ρ U) (fun _ => rfl) W H
      ((properties ρ U cp dense).2.2.isCompact_preimage cw) A op full
  let N : FiniteIndexNormalSubgroup (lattice σ V) := { toSubgroup := K.normalCore }
  obtain ⟨S,o,one,sub⟩ := lattice_detects σ V N
  intro x hx
  by_contra n
  have t := ((level_open σ V).isOpenMap_subtype_val _ o).preimage ct
  obtain ⟨r,⟨y,hy,e⟩,out⟩ := (rational_dense ρ (cosetAction ρ U)).exists_mem_open
    (t.inter (A.isClosed_of_isOpen op).isOpen_compl)
    ⟨x,⟨1,one,(MonoidHom.mem_ker.mp hx).symm⟩,n⟩
  change y.val = F (j ρ U r) at e
  rw [eq] at e
  have mem : σ r ∈ V := by
    change p σ V (j σ V r) ∈ V
    rw [← show y.val = j σ V r from e]
    exact y.property
  have hit : atLattice σ V ⟨r,mem⟩ ∈ S := (show y = atLattice σ V ⟨r,mem⟩ from
    Subtype.ext e) ▸ hy
  exact out (K.normalCore_le (sub ⟨r,mem⟩ hit))

include cp cw dense in
theorem commutator_in_closure [IsClosed (H : Set G)]
    (central : (p ((QuotientGroup.mk' H).comp ρ) (awayLevel W H)).ker ≤ Subgroup.center _)
    (D : Subgroup (GroupOf ρ U)) [D.Normal] (full : H ≤ D.map (p ρ U))
    (a : GroupOf ρ U) (x : (p ρ U).ker) : ⁅a,x.val⁆ ∈ closure (D : Set (GroupOf ρ U)) := by
  have := away_disconnected W H cw
  let q := QuotientGroup.mk' H
  let σ := q.comp ρ
  let V := awayLevel W H
  have cq : Continuous q := QuotientGroup.continuous_mk
  have d : DenseRange σ := (QuotientGroup.mk'_surjective H).denseRange.comp dense cq
  have cv : IsCompact (V : Set (G ⧸ H)) := cw.image cq
  obtain ⟨F,ct,eq⟩ := extend_lattice ρ U cp (j σ V)
    ((awayLevel U H).toSubgroup.comap (p σ V))
    ((properties σ V cv d).2.2.isCompact_preimage (cp.image cq))
    (fun r => ⟨ρ r.val,r.property,rfl⟩)
  have sq : p σ V ∘ F = q ∘ p ρ U := (rational_dense ρ (cosetAction ρ U)).equalizer
    ((projection_continuous _ _).comp ct) (cq.comp (projection_continuous _ _))
    (funext fun r => congrArg (p σ V) (eq r))
  have fx : F x.val ∈ (p σ V).ker := by
    rw [MonoidHom.mem_ker,show p σ V (F x.val) = q (p ρ U x.val) from congrFun sq _,
      MonoidHom.mem_ker.mp x.property,map_one]
  have kill : ⁅a,x.val⁆ ∈ F.ker := by
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact Subgroup.mem_center_iff.mp (central fx) (F a)
  apply mem_closure_iff.mpr
  intro T ot mem
  have o : IsOpen {k : GroupOf ρ U | k⁻¹ * ⁅a,x.val⁆ ∈ T} :=
    ot.preimage (continuous_id.inv.mul continuous_const)
  obtain ⟨K,op,small⟩ := Kernel.open_inside (level ρ U) (level_open ρ U) (compact ρ U cp)
    o (by simpa using mem)
  have sub := away_kernel_contained ρ U W H cp cw dense F ct eq (K ⊔ D)
    (Subgroup.isOpen_mono le_sup_left op) (full.trans (Subgroup.map_mono le_sup_right))
  obtain ⟨k,hk,z,hz,h⟩ := Subgroup.mem_sup_of_normal_right.mp (sub kill)
  refine ⟨z,?_,hz⟩
  have t : k⁻¹ * ⁅a,x.val⁆ ∈ T := small hk
  rwa [← h,inv_mul_cancel_left] at t

end
end ACSP.Arithmetic
