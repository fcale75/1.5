import ACSP.MeasurableTransgression
import ACSP.LatticeTheorem

/-!
# A central congruence kernel with trivial metaplectic kernel is trivial

For this implication only injectivity in transgression is needed.
Every character of the central kernel is invariant. A nonidentity
element would be distinguished by a locally constant character.
-/
namespace ACSP.Arithmetic
open Kernel Topology
attribute [local instance] Kernel.conjugation
noncomputable section
variable {R G : Type} [Group R] [Group G] [Group.IsPerfect R] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    (ρ : R →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (dense : DenseRange ρ) (triv : Subsingleton (MeasurableMeta ρ))

include cp dense triv in
theorem zero_invariant (f : circleCharacters (GroupOf ρ U) (p ρ U).ker) :
    ∀ x, f.val x = 0 := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := cp.locallyCompactSpace_of_mem_nhds_of_group (U.isOpen.mem_nhds U.one_mem)
  have := compact_kernel ρ U cp
  have ct : Continuous (p ρ U) := projection_continuous _ _
  obtain ⟨onto,o,_⟩ := properties ρ U cp dense
  have exists_b := cocycle_of_character (ρ := ρ) (j ρ U) (fun _ => rfl)
    ct o onto (level ρ U) (level_open ρ U) (compact ρ U cp)
  obtain ⟨b,hb⟩ := exists_b f
  obtain ⟨c,hc⟩ := exists_b ⟨0,zero_circle⟩
  have eq : metaClass ρ b = metaClass ρ c :=
    comparison_injective ρ (triv.elim _ _)
  obtain ⟨χ,cχ,hχ⟩ := Transgressed.fiber ct hb hc eq
  intro x
  have h : f.val x - 0 = (χ x.val).toAdd := hχ x
  rw [sub_zero,perfect_completion (j ρ U) (rational_dense _ _) χ cχ] at h
  exact h

include cp dense triv in
theorem central_kernel_trivial (cen : (p ρ U).ker ≤ Subgroup.center (GroupOf ρ U)) :
    (p ρ U).ker = ⊥ := by
  have := compact_kernel ρ U cp
  have := open_basis (p ρ U).ker
  let : CommGroup (p ρ U).ker :=
    { (inferInstance : Group (p ρ U).ker) with
      mul_comm := fun x y => Subtype.ext ((Subgroup.mem_center_iff.mp (cen y.property)) x.val) }
  have : NonarchimedeanAddGroup (Additive (p ρ U).ker) := by
    constructor
    intro W hW
    obtain ⟨V,h⟩ := NonarchimedeanGroup.is_nonarchimedean (Additive.ofMul ⁻¹' W) hW
    exact ⟨⟨V.toSubgroup.toAddSubgroup,V.isOpen⟩,h⟩
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  by_contra n
  let z : (p ρ U).ker := ⟨x,hx⟩
  have nz : Additive.ofMul z ≠ 0 := fun e => n (congrArg Subtype.val (Additive.ofMul.injective e))
  obtain ⟨χ,lc,ne⟩ := Characters.separate nz
  let f := fun a : (p ρ U).ker => toCircle (χ (Additive.ofMul a))
  have mem : f ∈ circleCharacters (GroupOf ρ U) (p ρ U).ker := by
    refine ⟨fun a b => ?_,(lc.comp toCircle).continuous,fun g a => ?_⟩
    · simp only [f,ofMul_mul,map_add]
    have e : g • a = a := by
      apply Subtype.ext
      change g*a.val*g⁻¹ = a.val
      rw [Subgroup.mem_center_iff.mp (cen a.property),mul_inv_cancel_right]
    rw [e]
  exact ne (toCircle_injective ((zero_invariant ρ U cp dense triv ⟨f,mem⟩ z).trans
    (map_zero toCircle).symm))

end
end ACSP.Arithmetic
