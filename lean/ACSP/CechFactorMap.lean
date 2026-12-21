import ACSP.CechCopies

/-! # Pullback on the second factor and a linear map of sections on the first -/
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

def factorMap (p : X ⟶ Spec (CommRingCat.of k)) : copies M I ⟶ copies P J :=
  biproduct.desc fun i => u ≫ multiplyBy p P c (f (b i))

theorem factorMap_in (i : I) :
    copyIn M i ≫ factorMap b c u f p = u ≫ multiplyBy p P c (f (b i)) :=
  biproduct.ι_desc _ _

theorem scalar_natural (a : k) :
    scalarMap p M a ≫ u = u ≫ scalarMap p P a := by
  ext V x
  exact u.app_smul (scalars p _ a) x

theorem factorMap_equivariant (over : s ≫ p = p) (h : Equivariant u η β) :
    Equivariant (factorMap b c u f p) (copyReflect η I) (copyReflect β J) := by
  unfold Equivariant
  apply biproduct.hom_ext'
  intro i
  change copyIn M i ≫ _ = copyIn M i ≫ _
  rw [← Category.assoc,factorMap_in,← Category.assoc,show copyIn M i ≫ _ = _ from
    copy_equivariant (η := η) i,Category.assoc η,← Functor.map_comp,factorMap_in]
  exact h.comp (multiplyBy_equivariant c over _)

theorem factorMap_component (j : J) (y : Y) :
    multiplyBy p M b y ≫ factorMap b c u f p ≫ copyOut P j =
    u ≫ scalarMap p P (c.coord j (f y)) := by
  rw [multiplyBy,Preadditive.sum_comp]
  simp_rw [Category.assoc,← Category.assoc (copyIn M _),factorMap_in,Category.assoc,
    multiply_project,← Category.assoc,scalar_natural]
  ext V x
  have h : ∑ i, b.coord i y * c.coord j (f (b i)) = c.coord j (f y) := by
    have r := congrArg (c.coord j ∘ f) (b.sum_repr y)
    simpa only [Function.comp_apply,map_sum,map_smul,smul_eq_mul,Basis.coord_apply] using r
  change sectionsAt (P := P) p _ x _ = _
  rw [map_sum]
  change ∑ i, scalars p V (c.coord j (f (b i))) •
    scalars p V (b.coord i y) • u.app V x = scalars p V (c.coord j (f y)) • u.app V x
  rw [← h,map_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,mul_smul,smul_comm]

theorem factorMap_product (y : Y) :
    multiplyBy p M b y ≫ factorMap b c u f p = u ≫ multiplyBy p P c (f y) := by
  apply biproduct.hom_ext
  intro j
  change _ ≫ copyOut P j = _ ≫ copyOut P j
  rw [Category.assoc,Category.assoc u,factorMap_component,multiply_project]

end
end ACSP.Inversion.ProjectivePair.Cech
