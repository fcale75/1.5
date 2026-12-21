import ACSP.Completion
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Degree one in the congruence tower

Use the ordinary group cohomology of each discrete subgroup with trivial
coefficients. Its canonical identification with homomorphisms defines
restriction by precomposition. The resulting direct limit is linearly
isomorphic to the continuous characters of the congruence kernel.
-/
namespace ACSP.Levels
open Kernel
open scoped Classical

universe u
variable {Γ : Type u} [Group Γ] {E A : Type*} [Group E] [Group A]
    [TopologicalSpace E] [TopologicalSpace A]
    (d : Γ →* E) (p : E →* A) (k : Type u) [Field k]

noncomputable section

abbrev GroupAt (U : (OpenSubgroup A)ᵒᵈ) : Subgroup Γ :=
  (pre p (OrderDual.ofDual U)).comap d

abbrev HOne (U : (OpenSubgroup A)ᵒᵈ) :=
  ↥(groupCohomology.H1 (Rep.trivial k (GroupAt d p U) k))

def homs (U : (OpenSubgroup A)ᵒᵈ) :
    HOne d p k U ≃ₗ[k] (Additive (GroupAt d p U) →+ k) :=
  (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k (GroupAt d p U) k)).toLinearEquiv

def homRestriction (U W : (OpenSubgroup A)ᵒᵈ) (h : U ≤ W) :
    (Additive (GroupAt d p U) →+ k) →ₗ[k] (Additive (GroupAt d p W) →+ k) :=
  let l : GroupAt d p W ≤ GroupAt d p U := Subgroup.comap_mono (Subgroup.comap_mono h)
  { toFun := fun f => f.comp (Subgroup.inclusion l).toAdditive
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def hOneRestriction (U W : (OpenSubgroup A)ᵒᵈ) (h : U ≤ W) :
    HOne d p k U →ₗ[k] HOne d p k W :=
  (homs d p k W).symm.toLinearMap.comp
    ((homRestriction d p k U W h).comp (homs d p k U).toLinearMap)

abbrev HOneLimit := Module.DirectLimit (HOne d p k) (hOneRestriction d p k)

variable [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]
    [Group.FG Γ] {d p k}

def compareLevel (dense : DenseRange d) (cofinal : Cofinal d) (cont : Continuous p)
    (ℓ : ℕ) [CharP k ℓ] (pos : 0 < ℓ) (U : (OpenSubgroup A)ᵒᵈ) :
    At p k U ≃ₗ[k] HOne d p k U :=
  (discreteEquiv dense cofinal (U := pre p (OrderDual.ofDual U))
    ((OrderDual.ofDual U).isOpen.preimage cont) ℓ pos).trans (homs d p k U).symm

omit [TotallyDisconnectedSpace E] in
theorem compatible (dense : DenseRange d) (cofinal : Cofinal d) (cont : Continuous p)
    (ℓ : ℕ) [CharP k ℓ] (pos : 0 < ℓ) (U W : (OpenSubgroup A)ᵒᵈ) (h : U ≤ W) :
    (compareLevel dense cofinal cont ℓ pos W).toLinearMap.comp (refineTo p k U W h) =
      (hOneRestriction d p k U W h).comp (compareLevel dense cofinal cont ℓ pos U).toLinearMap := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,compareLevel,hOneRestriction,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

/-- The comparison for a dense embedding defining the profinite topology. -/
def degree_one (dense : DenseRange d) (cofinal : Cofinal d) (cont : Continuous p)
    (op : IsOpenMap p) (ℓ : ℕ) [CharP k ℓ] (pos : 0 < ℓ) :
    HOneLimit d p k ≃ₗ[k] V p.ker k :=
  let change : Limit p k ≃ₗ[k] HOneLimit d p k :=
    Module.DirectLimit.congr (compareLevel dense cofinal cont ℓ pos)
      (compatible dense cofinal cont ℓ pos)
  change.symm.trans (equivalence p k op)

/-- In particular take the actual profinite completion of the initial
discrete group and the kernel of its congruence projection. -/
def congruence_tower (p : Hat Γ →* A) (cont : Continuous p)
    (op : IsOpenMap p) (ℓ : ℕ) [CharP k ℓ] (pos : 0 < ℓ) :
    HOneLimit (inclusion Γ) p k ≃ₗ[k] V p.ker k :=
  degree_one (inclusion_dense Γ) (inclusion_cofinal Γ) cont op ℓ pos

end
end ACSP.Levels
