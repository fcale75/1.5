import ACSP.KernelComparison
import ACSP.DegreeOne

/-!
# Degree one for the lattice cut out by a compact open subgroup

The direct limit of the cohomology of the discrete congruence
subgroups is the character space used by the arithmetic completion.
-/
namespace ACSP.Arithmetic
open Topology Levels Kernel
noncomputable section

variable (k : Type) [Field k]

def pull {C A : Type} [Group C] [Group A] [TopologicalSpace C] [TopologicalSpace A]
    (e : C ≃ₜ* A) : V A k ≃ₗ[k] V C k where
  toFun f := ⟨f.val ∘ e,fun x y => by simp only [Function.comp_apply,map_mul,f.property.1],
    f.property.2.comp_continuous e.continuous⟩
  invFun f := ⟨f.val ∘ e.symm,fun x y => by simp only [Function.comp_apply,map_mul,f.property.1],
    f.property.2.comp_continuous e.symm.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (funext fun x => congrArg f.val (e.apply_symm_apply x))
  right_inv f := Subtype.ext (funext fun x => congrArg f.val (e.symm_apply_apply x))

variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] (ρ : R →* G) (U : OpenSubgroup G)
    (cp : IsCompact (U : Set G))

omit [T2Space G] in
theorem congruence_onto (dense : DenseRange ρ) :
    Function.Surjective (congruence ρ U cp) := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp cp
  exact hatMap_onto (atLevel ρ U.toSubgroup) (dense_atLevel dense U.isOpen)

theorem congruence_open (dense : DenseRange ρ) : IsOpenMap (congruence ρ U cp) := by
  have c := congruence_continuous ρ U cp
  exact open_of_quotient (c.isClosedMap.isQuotientMap c (congruence_onto ρ U cp dense))

def lattice_tower [Group.FG (lattice ρ U)] (dense : DenseRange ρ) (ℓ : ℕ) [CharP k ℓ]
    (pos : 0 < ℓ) :
    HOneLimit (inclusion (lattice ρ U)) (congruence ρ U cp) k ≃ₗ[k] V (p ρ U).ker k :=
  (congruence_tower _ (congruence_continuous ρ U cp) (congruence_open ρ U cp dense)
    ℓ pos).trans (pull k (kernelEquiv ρ U cp).symm)

end
end ACSP.Arithmetic
