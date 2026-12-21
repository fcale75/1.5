import ACSP.SectionCopies

/-! # The product of a section and a Čech class -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {M : X.Modules} {D : Atlas X s o}
    {I Y : Type} [Fintype I] [AddCommGroup Y] [Module k Y]
    {Z : Type} [AddCommGroup Z] [Module k Z]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable (b : Basis I k Y)

theorem multiply_project (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules) (i : I) (y : Y) :
    multiplyBy p M b y ≫ copyOut M i = scalarMap p M (b.coord i y) := by
  classical
  rw [multiplyBy,Preadditive.sum_comp,Finset.sum_eq_single i]
  · have e : copyIn M i ≫ copyOut M i = 𝟙 M := biproduct.ι_π_self (fun _ : I => M) i
    rw [Category.assoc,e,Category.comp_id]
  · intro j _ ne
    have e : copyIn M j ≫ copyOut M i = 0 := biproduct.ι_π_ne (fun _ : I => M) ne
    rw [Category.assoc,e,comp_zero]
  · simp

theorem project_cycles (i : I) (y : Y) (z : cycles p D M) :
    onCycles p D (copyOut M i) (onCycles p D (multiplyBy p M b y) z) = b.coord i y • z := by
  rw [← map_composite,multiply_project]
  apply Subtype.ext
  funext J
  exact scalarMap_apply p M (b.coord i y) _ _

variable [CharP k 2]

abbrev firstCohomology (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o) (M : X.Modules) :=
  cycles p D M ⧸ (delta p D M).range

def copyClass (K : Y →ₗ[k] firstCohomology p D M →ₗ[k] Z) :
    cycles p D (copies M I) →ₗ[k] Z :=
  ∑ i, (K (b i)).comp ((delta p D M).range.mkQ.comp (onCycles p D (copyOut M i)))

variable (K : Y →ₗ[k] firstCohomology p D M →ₗ[k] Z)

theorem copyClass_boundary (c : group p (copies M I) D 0) :
    copyClass b K (delta p D (copies M I) c) = 0 := by
  rw [copyClass,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,map_delta,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _),map_zero]

theorem copyClass_product (y : Y) (z : cycles p D M) :
    copyClass b K (onCycles p D (multiplyBy p M b y) z) = K y ((delta p D M).range.mkQ z) := by
  rw [copyClass,LinearMap.sum_apply]
  have eq := congrArg (fun a => K a ((delta p D M).range.mkQ z)) (b.sum_repr y)
  refine Eq.trans ?_ eq
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,LinearMap.comp_apply,
    project_cycles,Basis.coord_apply]

end
end ACSP.Inversion.ProjectivePair.Cech
