import ACSP.ProductLineCopies
import ACSP.AffineFirstEdge

/-! # Flat base change on first cohomology for a finite algebra -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Module
noncomputable section
variable {X Y : Scheme.{0}} {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {L M N : X.Modules} {P : Y.Modules}
    {I : Type} [Fintype I]
set_option maxHeartbeats 1300000

namespace FirstSpace
open ACSP.TwoLines.FiniteKernel
variable {C D : FirstSpace k} (Q : Coefficients D A) (π : Map C D)
    (b : Basis I k A)

open Scheme.Modules
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
namespace Coefficients

open TensorProduct
variable [CharP k 2] {V : Type} [AddCommGroup V] [Module k V] (j : V ≃ₗ[k] C.H1)

theorem pullFirstOver_pre {o : X} {s : X ⟶ X} {w : Y} {t : Y ⟶ Y}
    (e : f ≫ p = q) (D : Atlas X s o) (E : Atlas Y t w)
    (van : affineAcyclic P) (u : M ⟶ (pushforward f).obj P) (a : L ⟶ M)
    (x : firstCohomology p D L) :
    pullFirstOver e D E van u (firstMap p D a x) =
      pullFirstOver e D E van (a ≫ u) x := by
  subst q
  change pullFirst p D E van u (firstMap p D a x) = pullFirst p D E van (a ≫ u) x
  simp only [pullFirst,LinearMap.comp_apply,firstMap_comp]

def intoCopies : A ⊗[k] V ≃ₗ[k] firstCohomology C.p C.D (copies C.L I) :=
  (TensorProduct.congr (LinearEquiv.refl k A) j).trans (copiesEquiv b C.p C.D C.L).symm

theorem intoCopies_basis (i : I) (v : V) :
    intoCopies b j (b i ⊗ₜ[k] v) = firstMap C.p C.D (copyIn C.L i) (j v) := by
  apply (copiesEquiv b C.p C.D C.L).injective
  rw [intoCopies,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    TensorProduct.congr_tmul,LinearEquiv.refl_apply]
  obtain ⟨z,hz⟩ := (delta C.p C.D C.L).range.mkQ_surjective (j v)
  rw [← hz,← multiplyBy_basis (p := C.p) b i]
  exact (toTensor_product b (b i) z).symm

theorem comparison_expansion :
    Q.comparison π j =
      (pullFirstOver π.over C.D D.D D.van (Q.expansion π b)).comp
        (intoCopies b j).toLinearMap := by
  apply TensorProduct.ext
  apply b.ext
  intro i
  apply LinearMap.ext
  intro x
  change Q.comparison π j (b i ⊗ₜ[k] x) =
    pullFirstOver π.over C.D D.D D.van (Q.expansion π b) (intoCopies b j (b i ⊗ₜ[k] x))
  rw [comparison_tmul,intoCopies_basis]
  rw [pullFirstOver_pre,Q.expansion_component,pull_post]
  rfl

theorem comparison_bijective [FiniteDimensional k A]
    (sq : IsPullback π.f Q.projection.left C.p (base k A).hom)
    (line : LocalFrameMap.locallyFreeOne C.L) (l : (pullback π.f).obj C.L ≅ D.L)
    (hl : π.lift = alongSection l) : Function.Bijective (Q.comparison π j) := by
  let basis := Module.finBasis k A
  have : IsAffine (base k A).left := isAffine_Spec _
  have : IsAffineHom π.f := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance
  have := Q.expansion_iso π basis sq line l hl
  rw [Q.comparison_expansion π basis j]
  exact (affine_first_bijective C.D D.D π.over D.van (Q.expansion π basis)).comp
    (intoCopies basis j).bijective

end Coefficients
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
