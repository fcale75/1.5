import ACSP.ArithmeticLevel
import ACSP.AbelianQuotient

/-!
# Comparison of the two congruence kernels

Restrict the profinite isomorphism to kernels. On abelianizations
use the closure of the commutator subgroup on both sides.
-/
namespace ACSP.Arithmetic
open Topology Levels Kernel
noncomputable section

variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] (ρ : R →* G) (U : OpenSubgroup G)
    (cp : IsCompact (U : Set G))

def kernelEquiv : (congruence ρ U cp).ker ≃ₜ* (p ρ U).ker where
  toFun z := ⟨(latticeEquiv ρ U cp z.val).val,by
    rw [MonoidHom.mem_ker,comparison,MonoidHom.mem_ker.mp z.property]; rfl⟩
  invFun g :=
    let x : level ρ U := ⟨g.val,by
      change p ρ U g.val ∈ U
      rw [MonoidHom.mem_ker.mp g.property]
      exact U.one_mem⟩
    ⟨(latticeEquiv ρ U cp).symm x,by
      rw [MonoidHom.mem_ker]
      apply Subtype.ext
      rw [← comparison,ContinuousMulEquiv.apply_symm_apply]
      exact g.property⟩
  left_inv z := Subtype.ext ((latticeEquiv ρ U cp).symm_apply_apply _)
  right_inv g := Subtype.ext (congrArg (fun t : level ρ U => t.val) ((latticeEquiv ρ U cp).apply_symm_apply _))
  map_mul' z w := Subtype.ext (congrArg (fun t : level ρ U => t.val) (map_mul (latticeEquiv ρ U cp) z.val w.val))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((latticeEquiv ρ U cp).continuous.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (latticeEquiv ρ U cp).symm.continuous.comp (continuous_subtype_val.subtype_mk _)

variable {C H : Type*} [Group C] [Group H] [TopologicalSpace C] [TopologicalSpace H]
    [IsTopologicalGroup C] [IsTopologicalGroup H] (e : C ≃ₜ* H)

theorem image_commutator :
    (commutator C).topologicalClosure.map e.toMulEquiv.toMonoidHom =
      (commutator H).topologicalClosure := by
  have eq : (commutator C).map e.toMulEquiv.toMonoidHom = commutator H := by
    unfold commutator
    rw [Subgroup.map_commutator,Subgroup.map_top,MonoidHom.range_eq_top.mpr e.surjective]
  apply SetLike.coe_injective
  change e.toHomeomorph '' closure (commutator C : Set C) = closure (commutator H : Set H)
  rw [Homeomorph.image_closure]
  exact congrArg closure (congrArg (fun s : Subgroup H => (s : Set H)) eq)

def abEquiv : Ab C ≃ₜ+ Ab H :=
  let a := QuotientGroup.congr _ _ e.toMulEquiv (image_commutator e)
  { toAddEquiv := MulEquiv.toAdditive a
    continuous_toFun := by
      change Continuous a
      apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      exact QuotientGroup.continuous_mk.comp e.continuous
    continuous_invFun := by
      change Continuous a.symm
      apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      exact QuotientGroup.continuous_mk.comp e.symm.continuous }

theorem abEquiv_apply (x : C) :
    abEquiv e (Additive.ofMul (Kernel.q C x)) = Additive.ofMul (Kernel.q H (e x)) := rfl

end
end ACSP.Arithmetic
