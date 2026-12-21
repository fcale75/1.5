import ACSP.CechFactorMap

/-! # The map on first cohomology is the tensor product -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {M P Q : X.Modules} {D : Atlas X s o}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {β : P ⟶ (Scheme.Modules.pushforward s).obj P}
    {over : s ≫ p = p} {U : X.Opens}
    {I Y : Type} [Fintype I] [AddCommGroup Y] [Module k Y]
    {J W : Type} [Fintype J] [AddCommGroup W] [Module k W]
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable (b : Basis I k Y) (c : Basis J k W) (u : M ⟶ P) (f : Y →ₗ[k] W)

theorem multiplyBy_basis (i : I) : multiplyBy p M b (b i) = copyIn M i := by
  classical
  apply biproduct.hom_ext
  intro j
  change _ ≫ copyOut M j = copyIn M i ≫ copyOut M j
  rw [multiply_project,Basis.coord_apply]
  by_cases h : i = j
  · subst j
    rw [show copyIn M i ≫ copyOut M i = 𝟙 M from biproduct.ι_π_self (fun _ : I => M) i]
    ext V x
    change scalars p V _ • x = x
    simp
  rw [show copyIn M i ≫ copyOut M j = 0 from biproduct.ι_π_ne (fun _ : I => M) h]
  ext V x
  rw [Scheme.Modules.Hom.zero_app]
  change scalars p V _ • x = 0
  simp [Ne.symm h]

variable [CharP k 2]
def firstMap (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o) (u : M ⟶ P) :
    firstCohomology p D M →ₗ[k] firstCohomology p D P :=
  (delta p D M).range.mapQ (delta p D P).range (onCycles p D u) (by
    rintro _ ⟨a,rfl⟩
    rw [Submodule.mem_comap,map_delta]
    exact LinearMap.mem_range_self _ _)

theorem factorMap_class (z : cycles p D (copies M I)) :
    toTensor c p D P ((delta p D (copies P J)).range.mkQ
      (onCycles p D (factorMap b c u f p) z)) =
    TensorProduct.map f (firstMap p D u)
      (toTensor b p D M ((delta p D (copies M I)).range.mkQ z)) := by
  rw [← copy_decomposition z,map_sum,map_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← multiplyBy_basis (p := p) b i,← map_composite,factorMap_product,map_composite,
    toTensor_product,toTensor_product,TensorProduct.map_tmul]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech
