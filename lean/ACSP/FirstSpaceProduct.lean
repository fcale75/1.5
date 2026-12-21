import ACSP.FirstSpaceTranslation
import ACSP.ThetaSquareScalars

/-! # Extending automorphisms to the product with an affine scheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 1000000
namespace FirstSpace
variable {D : FirstSpace k} {A : Type} [CommRing A] [Algebra k A]
open ACSP.TwoLines.FiniteKernel
namespace BaseChange
variable {V : Type} [AddCommGroup V] [Module k V]
    {j : V ≃ₗ[k] D.H1} {U : BaseChange j A}

structure ProductData (U : BaseChange j A) where
  ρ : U.space.overSpace ⟶ base k A
  cart : IsPullback U.π.f ρ.left D.p (base k A).hom
  line : (pullback U.π.f).obj D.L ≅ U.space.L
  along : U.π.lift = alongSection line
  functions : IsIso ρ.left.appTop
  compatible : ∀ a : A, U.P.sections a =
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ ρ.left.appTop).hom a

namespace ProductData
variable (P : U.ProductData)

include P in
theorem bijective : Function.Bijective U.P.sections := by
  have h := (ConcreteCategory.isIso_iff_bijective _).mp P.functions
  have i := (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (CommRingCat.of A)).inv).mp inferInstance
  have eq : ⇑U.P.sections = fun a =>
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ P.ρ.left.appTop).hom a := funext P.compatible
  rw [eq]
  exact h.comp i

theorem joint (f g : U.space.overSpace ⟶ U.space.overSpace)
    (e : f ≫ U.π.underlying = g ≫ U.π.underlying) (h : f ≫ P.ρ = g ≫ P.ρ) :
    f = g := by
  ext1
  apply P.cart.hom_ext
  · exact congrArg (fun m : U.space.overSpace ⟶ D.overSpace => m.left) e
  · exact congrArg (fun m : U.space.overSpace ⟶ base k A => m.left) h

def upstairs (f : D.X ⟶ D.X) (hf : f ≫ D.p = D.p) : U.space.X ⟶ U.space.X :=
  P.cart.lift (U.π.f ≫ f) P.ρ.left (by rw [Category.assoc,hf,P.cart.w])

theorem fst (f : D.X ⟶ D.X) (hf : f ≫ D.p = D.p) :
    P.upstairs f hf ≫ U.π.f = U.π.f ≫ f := P.cart.lift_fst _ _ _

theorem snd (f : D.X ⟶ D.X) (hf : f ≫ D.p = D.p) :
    P.upstairs f hf ≫ P.ρ.left = P.ρ.left := P.cart.lift_snd _ _ _

theorem inverse (f g : D.X ⟶ D.X) (hf : f ≫ D.p = D.p) (hg : g ≫ D.p = D.p)
    (h : f ≫ g = 𝟙 _) : P.upstairs f hf ≫ P.upstairs g hg = 𝟙 _ := by
  apply P.cart.hom_ext
  · rw [Category.assoc,P.fst,← Category.assoc,P.fst,Category.assoc,h,
      Category.comp_id,Category.id_comp]
  · rw [Category.assoc,P.snd,P.snd,Category.id_comp]

theorem iso (f : D.X ⟶ D.X) (hf : f ≫ D.p = D.p) [IsIso f] :
    IsIso (P.upstairs f hf) := by
  have hi : inv f ≫ D.p = D.p := by
    apply (cancel_epi f).mp
    rw [IsIso.hom_inv_id_assoc,hf]
  exact ⟨P.upstairs (inv f) hi,P.inverse f _ hf hi (IsIso.hom_inv_id f),
    P.inverse _ f hi hf (IsIso.inv_hom_id f)⟩

end ProductData
end BaseChange
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
