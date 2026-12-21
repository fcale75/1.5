import ACSP.ProperProductFunctions
import ACSP.FirstSpaceProduct

/-! # Recovering the second projection from the action of the test algebra -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 1000000
namespace FirstSpace
variable {D : FirstSpace k} {A : Type} [CommRing A] [Algebra k A]
open ACSP.TwoLines.FiniteKernel

namespace Coefficients
variable (P : Coefficients D A)

def toAffine : D.X ⟶ Spec (CommRingCat.of A) :=
  D.X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom P.sections)

omit [CharP k 2] in
theorem on_functions :
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ P.toAffine.appTop =
      CommRingCat.ofHom P.sections := by
  rw [toAffine,Scheme.Hom.comp_appTop,Scheme.toSpecΓ_appTop,
    ← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]

def projection : D.overSpace ⟶ base k A :=
  Over.homMk P.toAffine (by
    change P.toAffine ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = D.p
    apply ext_of_isAffine
    apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of k)).inv).mp
    rw [Scheme.Hom.comp_appTop,← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc,P.on_functions]
    ext t
    exact P.extendsK t)

end Coefficients

namespace BaseChange
variable {V : Type} [AddCommGroup V] [Module k V]
    {j : V ≃ₗ[k] D.H1} (U : BaseChange j A)

structure PullbackData (U : BaseChange j A) where
  cart : IsPullback U.π.f U.P.projection.left D.p (base k A).hom
  line : (pullback U.π.f).obj D.L ≅ U.space.L
  along : U.π.lift = alongSection line

def PullbackData.product {U : BaseChange j A} (P : U.PullbackData)
    [AlgebraicGeometry.IsIntegral D.X] [IsProper D.p]
    {e : Spec (CommRingCat.of k) ⟶ D.X} (rat : e ≫ D.p = 𝟙 _) : U.ProductData where
  ρ := U.P.projection
  cart := P.cart
  line := P.line
  along := P.along
  functions := proper_product_functions rat P.cart
  compatible a := congrArg (fun t : CommRingCat.of A ⟶ Γ(U.space.X,⊤) => t.hom a)
    U.P.on_functions.symm

end BaseChange
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
