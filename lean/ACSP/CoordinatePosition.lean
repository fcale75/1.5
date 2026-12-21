import ACSP.NormalizeDirection
import ACSP.Position

/-!
# The coordinate subgroup in Proposition 4.1

The projection π collects the prescribed places and the auxiliary
place. On rational points the topology induced by π is pointwise
convergence on the rational Hermitian space at those places.
Only the two norm statements enter the choice of rational basis.
-/
namespace ACSP.Hermitian.Form
open Filter Topology Detection
open scoped commutatorElement

variable {G A E F R : Type*} [Group G] [Group A] [Group E] [Group F] [Group R]
    [TopologicalSpace G] [TopologicalSpace A] {π : G →* A} {v : Factor R G}
    {D : Type*} [DivisionRing D] [StarRing D] {V : Type*} [AddCommGroup V] [Module D V]
    {H : Form D V} {e u : V}

theorem span_of_direction {g T : H.group} {x : V}
    {b a : D} (nb : b ≠ 0) (hx : b • H.perp e (H.matrix g e) = x)
    (eq : x = a • T.val u) : ∃ c d : D, g.val e = c • e + d • T.val u := by
  have h := congrArg (fun z : V => b⁻¹ • z) (hx.trans eq)
  simp only [← mul_smul,inv_mul_cancel₀ nb,one_smul] at h
  refine ⟨H.h (g.val e) e * (H.h e e)⁻¹,b⁻¹*a,?_⟩
  rw [← h]
  change g.val e = _ + (g.val e - _)
  unfold matrix
  rw [add_comm,sub_add_cancel]

variable [TopologicalSpace V] {ρ : H.group →* G} {M : OpenSubgroup G}

theorem near_places (op : IsOpenMap π) (cv : Continuous v.part)
    (top : TopologicalSpace.induced H.matrix inferInstance =
      TopologicalSpace.induced (π.comp ρ) inferInstance)
    (supp : π.ker ≤ M.toSubgroup) (localV : π.ker ≤ v.part.ker)
    {B : Set G} (hB : B ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 (id : V → V), ∀ g : H.group, H.matrix g ∈ W → ρ g ∈ M ∧ v.part (ρ g) ∈ B := by
  let Z := (M : Set G) ∩ v.part ⁻¹' interior B
  have openZ : IsOpen Z := M.isOpen.inter (isOpen_interior.preimage cv)
  have oneZ : (1:G) ∈ Z :=
    ⟨M.one_mem,show v.part 1 ∈ interior B by rw [map_one]; exact mem_interior_iff_mem_nhds.mpr hB⟩
  have o : IsOpen[TopologicalSpace.induced H.matrix inferInstance]
      ((π.comp ρ) ⁻¹' (π '' Z)) := by
    rw [top]
    exact isOpen_induced_iff.mpr ⟨_,op Z openZ,rfl⟩
  obtain ⟨W,hw,eq⟩ := isOpen_induced_iff.mp o
  have one : id ∈ W := by
    change 1 ∈ H.matrix ⁻¹' W
    rw [eq]
    exact ⟨1,oneZ,by simp⟩
  refine ⟨W,hw.mem_nhds one,?_⟩
  intro g hg
  obtain ⟨y,⟨hy,hv⟩,ey⟩ := (Set.ext_iff.mp eq g).mp hg
  have ker : y⁻¹ * ρ g ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,ey,MonoidHom.comp_apply,inv_mul_cancel]
  have mem := M.mul_mem hy (supp ker)
  rw [mul_inv_cancel_left] at mem
  have a := MonoidHom.mem_ker.mp (localV ker)
  rw [map_mul,map_inv,inv_mul_eq_one] at a
  exact ⟨mem,by rw [← a]; exact interior_subset hv⟩

variable [TopologicalSpace D] [IsTopologicalRing D] [IsTopologicalAddGroup V]
    [ContinuousSMul D V] [CharZero D] [ContinuousInv₀ D] [T1Space D] [NeBot (𝓝[≠] (0:D))]
    {j : H.group →* E} {p : E →* G} {φ : F →* E} {s : H.group}

theorem coordinate_position
    (ct : Continuous (fun z : V × V => H.h z.1 z.2))
    (he : H.h e e ≠ 0) (eu : H.h e u = 0) (hu : H.h u u = 1)
    (pos : ∀ x, H.h e x = 0 → H.h x x ≠ 0 → Represented (H.h x x))
    (approx : NormApproximation D)
    (op : IsOpenMap π) (cp : Continuous π) (cv : Continuous v.part)
    (top : TopologicalSpace.induced H.matrix inferInstance =
      TopologicalSpace.induced (π.comp (p.comp j)) inferInstance)
    (supp : π.ker ≤ M.toSubgroup) (localV : π.ker ≤ v.part.ker)
    (reflect : ∀ x, H.h x e = 0 → s.val x = -x)
    (coord : ∀ a : H.group, a.val ∈ H.supported e u → j a ∈ φ.range) :
    CoordinatePosition j p φ v (j s) M := by
  intro B hB
  obtain ⟨W,hW,allow⟩ := near_places op cv top supp localV hB
  obtain ⟨U,hU,basis⟩ := change_basis ct hu pos approx eu hW
  obtain ⟨O,hO,acc,span⟩ := prescribe ct he eu hU _ _ op cp top
  refine ⟨O,hO,acc,?_⟩
  intro g hg
  obtain ⟨b,nb,dir⟩ := span g hg
  have ex : H.h e (b • H.perp e (H.matrix g e)) = 0 := by
    rw [H.mul_right,H.symm _ e,perp_orthogonal he,star_zero,zero_mul]
  obtain ⟨T,hT,fix,a,eq⟩ := basis _ dir ex
  obtain ⟨mem,small⟩ := allow _ hT
  have line := span_of_direction (g := g) (T := T) nb rfl eq
  have inc : (T⁻¹ * ⁅g,s⁆ * T).val ∈ H.supported e u :=
    two_axes s.val g.val T.val reflect g.property T.property fix line
  obtain ⟨z,hz⟩ := coord _ inc
  refine ⟨T,z,mem,small,?_⟩
  change j T * φ z * (j T)⁻¹ = _
  rw [hz,map_mul,map_mul,map_inv,map_commutatorElement,← mul_assoc,← mul_assoc,
    mul_inv_cancel,one_mul,mul_inv_cancel_right]

end ACSP.Hermitian.Form
