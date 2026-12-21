import ACSP.CechProductClass

/-! # First Čech cohomology of a direct sum of copies of a bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {M : X.Modules} {D : Atlas X s o}
    {I Y : Type} [Fintype I] [AddCommGroup Y] [Module k Y]
    {Z : Type} [AddCommGroup Z] [Module k Z]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable (b : Basis I k Y)

open scoped TensorProduct

theorem copy_decomposition (z : cycles p D (copies M I)) :
    ∑ i : I, onCycles p D (copyIn M i) (onCycles p D (copyOut M i) z) = z := by
  have eq : ∑ i : I, copyOut M i ≫ copyIn M i = 𝟙 (copies M I) :=
    biproduct.total (f := fun _ : I => M)
  apply Subtype.ext
  rw [Submodule.coe_sum]
  funext J
  rw [Finset.sum_apply]
  have h := congrArg (sectionsAt (P := copies M I) p (region D J.val) (z.val J)) eq
  rw [map_sum] at h
  exact h

variable [CharP k 2]

def toTensor (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o) (M : X.Modules) :
    firstCohomology p D (copies M I) →ₗ[k] Y ⊗[k] firstCohomology p D M :=
  (delta p D (copies M I)).range.liftQ (copyClass b (TensorProduct.mk k Y _)) (by
    rintro _ ⟨c,rfl⟩
    exact copyClass_boundary b _ c)

theorem toTensor_product (y : Y) (z : cycles p D M) :
    toTensor b p D M ((delta p D (copies M I)).range.mkQ
      (onCycles p D (multiplyBy p M b y) z)) = y ⊗ₜ[k] ((delta p D M).range.mkQ z) :=
  copyClass_product b (TensorProduct.mk k Y _) y z

theorem toTensor_onto : Function.Surjective (toTensor b p D M) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul y z =>
    obtain ⟨c,rfl⟩ := (delta p D M).range.mkQ_surjective z
    exact ⟨_,toTensor_product b y c⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨c,rfl⟩ := hy
    exact ⟨a+c,map_add _ _ _⟩

theorem toTensor_injective : Function.Injective (toTensor b p D M) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := (delta p D (copies M I)).range.mkQ_surjective x
  change copyClass b (TensorProduct.mk k Y (firstCohomology p D M)) z = 0 at hx
  have vanish (i : I) : onCycles p D (copyOut M i) z ∈ (delta p D M).range := by
    let e := (TensorProduct.lid k (firstCohomology p D M)).toLinearMap.comp
      (TensorProduct.map (b.coord i) (LinearMap.id (R := k)))
    have eq := congrArg e hx
    rw [copyClass,LinearMap.sum_apply,map_sum,map_zero,Finset.sum_eq_single i] at eq
    · apply (Submodule.Quotient.mk_eq_zero _).mp
      simpa [e,Basis.coord_apply] using eq
    · intro j _ ne
      simp [e,Basis.coord_apply,Ne.symm ne]
    · simp
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,← copy_decomposition z]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨w,hw⟩ := vanish i
  rw [← hw,map_delta]
  exact LinearMap.mem_range_self _ _

def copiesEquiv (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o) (M : X.Modules) :
    firstCohomology p D (copies M I) ≃ₗ[k] Y ⊗[k] firstCohomology p D M :=
  LinearEquiv.ofBijective (toTensor b p D M) ⟨toTensor_injective b,toTensor_onto b⟩

theorem copyClass_eq (cross : (Y ⊗[k] firstCohomology p D M) ≃ₗ[k] Z)
    (z : cycles p D (copies M I)) :
    copyClass b (TensorProduct.curry cross.toLinearMap) z =
      cross (copiesEquiv b p D M ((delta p D (copies M I)).range.mkQ z)) := by
  change _ = cross (copyClass b (TensorProduct.mk k Y (firstCohomology p D M)) z)
  rw [copyClass,copyClass,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech

namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory Module NumberField Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech
open scoped TensorProduct
noncomputable section
variable {F I k X₀ B₁ Z Y J : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    [Field k] [CharP k 2] [AddCommGroup X₀] [AddCommGroup B₁] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [Module k Y] [Fintype J]
    {X : Scheme.{0}} {o : X} {s : X ⟶ X} {p : X ⟶ Spec (CommRingCat.of k)}
    {D : Atlas X s o} {M : X.Modules} {η : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {over : s ≫ p = p}

/-- The first direct image in coordinates on the space of sections of the first factor. -/
def externalSections (T : TateLevels F I k Z X₀) (C : SquareChart η D over)
    (value : B₁ → Y →ₗ[k] k) (b : Basis J k Y)
    (cross : (Y ⊗[k] firstCohomology p D M) ≃ₗ[k] (T.level 1).space) :
    InitialSections T C value where
  initial := copies M J
  reflect := copyReflect η J
  multiply := multiplyBy p M b
  equivariant := multiplyBy_equivariant b over
  ordinary := ((copiesEquiv b p D M).trans cross).toLinearMap.comp (delta p D (copies M J)).range.mkQ
  product := copySection b C
  product_eq := multiplyBy_section b C
  atPoint x := copyValue b C (value x)
  evaluate x y := by rw [copy_evaluate]

omit [Fintype I] [DecidableEq I] [AddCommGroup B₁] in
theorem externalSections_product (T : TateLevels F I k Z X₀) (C : SquareChart η D over)
    (value : B₁ → Y →ₗ[k] k) (b : Basis J k Y)
    (cross : (Y ⊗[k] firstCohomology p D M) ≃ₗ[k] (T.level 1).space)
    (y : Y) (z : cycles p D M) :
    let G := externalSections T C value b cross
    G.ordinary (onCycles p D (G.multiply y) z) = cross (y ⊗ₜ[k] (delta p D M).range.mkQ z) :=
  congrArg cross (toTensor_product b y z)

end
end ACSP.Arithmetic.HamiltonSplit
