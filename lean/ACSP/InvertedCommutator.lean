import ACSP.InvertedLevel
import ACSP.Away

/-!
# Centralizing the commutators of the preimage of one factor

Let P be the preimage of H. Suppose P acts trivially on C/N.
For a projecting to a commuting factor, x ↦ [a,x] mod N is a
homomorphism from P to the abelian group C/N. It vanishes on [P,P].
-/
namespace ACSP.Kernel
open Topology
open scoped commutatorElement
attribute [local instance] conjugation
noncomputable section
variable {G E : Type} [Group G] [Group E] (p : E →* G) (H : Subgroup G)
    (N : Subgroup p.ker) [N.Normal]
    (fixed : ∀ a : E, p a ∈ H → ∀ x : p.ker, (a • x)*x⁻¹ ∈ N)

include fixed in
theorem trivial_action (x : H.comap p) (z : p.ker) :
    QuotientGroup.mk' N (x.val • z) = QuotientGroup.mk' N z :=
  QuotientGroup.eq_iff_div_mem.mpr (by rw [div_eq_mul_inv]; exact fixed _ x.property z)

include fixed in
theorem abelian_target : IsMulCommutative (p.ker ⧸ N) := by
  rw [isMulCommutative_iff]
  intro a b
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N b
  have hx : p x.val ∈ H := by rw [MonoidHom.mem_ker.mp x.property]; exact H.one_mem
  have e := trivial_action p H N fixed ⟨x.val,hx⟩ y
  change QuotientGroup.mk' N (x*y*x⁻¹) = _ at e
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at e
  exact e

include fixed in
theorem commutator_trivial (a : E) (apart : ∀ h ∈ H, Commute (p a) h)
    {x : E} (hx : x ∈ ⁅H.comap p,H.comap p⁆) : ⁅a,x⁆ ∈ N.map p.ker.subtype := by
  have := abelian_target p H N fixed
  let d : H.comap p → p.ker := fun y => ⟨⁅a,y.val⁆,by
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact apart _ y.property⟩
  let q := QuotientGroup.mk' N
  have mul (y z : H.comap p) : q (d (y*z)) = q (d y) * q (d z) := by
    have e : d (y*z) = d y * (y.val • d z) := by
      apply Subtype.ext
      change ⁅a,y.val*z.val⁆ = ⁅a,y.val⁆ * (y.val*⁅a,z.val⁆*y.val⁻¹)
      simp only [commutatorElement_def]
      group
    rw [e,map_mul]
    exact congrArg (q (d y) * ·) (trivial_action p H N fixed y (d z))
  let f : H.comap p →* (p.ker ⧸ N) := MonoidHom.mk' (fun y => q (d y)) mul
  have h : (commutator (H.comap p)).map (H.comap p).subtype = ⁅H.comap p,H.comap p⁆ := by
    rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top,Subgroup.range_subtype]
  rw [← h] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  have e : f z = 1 := Abelianization.commutator_subset_ker f hz
  exact ⟨d z,(QuotientGroup.eq_one_iff _).mp e,rfl⟩

variable [TopologicalSpace G] [T2Space G] [TopologicalSpace E] [IsTopologicalGroup E]

include fixed in
theorem commutator_closure (ct : Continuous p) (cl : IsClosed (N : Set p.ker))
    (full : (p.ker : Set E) ⊆ closure ((⁅H.comap p,H.comap p⁆ : Subgroup E) : Set E))
    (a : E) (apart : ∀ h ∈ H, Commute (p a) h) (x : p.ker) :
    (a • x)*x⁻¹ ∈ N := by
  have k : IsClosed (p.ker : Set E) := isClosed_singleton.preimage ct
  have n : IsClosed (N.map p.ker.subtype : Set E) :=
    k.isClosedEmbedding_subtypeVal.isClosedMap _ cl
  have c : Continuous (fun y : E => ⁅a,y⁆) :=
    ((continuous_const.mul continuous_id).mul continuous_const).mul continuous_id.inv
  have e : ⁅a,x.val⁆ ∈ N.map p.ker.subtype :=
    closure_minimal (fun _ h => commutator_trivial p H N fixed a apart h)
      (n.preimage c) (full x.property)
  obtain ⟨z,hz,eq⟩ := e
  exact (show z = (a • x)*x⁻¹ from Subtype.ext eq) ▸ hz

end
end ACSP.Kernel
