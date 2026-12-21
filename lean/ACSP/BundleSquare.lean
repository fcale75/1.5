import ACSP.InversionFixedChart
import ACSP.CechGluing

/-! # The tensor square of an invertible sheaf, in terms of sections

A product is locally the ordinary multiplication of functions in a
frame. We do not require tensor products of sections to compute sections
of the tensor square on nontrivializing opens.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {L M N : X.Modules} {U V W : X.Opens}

structure SectionProduct (L M : X.Modules) where
  mul : ∀ U : X.Opens, Γ(L,U) →ₗ[Γ(X,U)] Γ(L,U) →ₗ[Γ(X,U)] Γ(M,U)
  res : ∀ {U V : X.Opens} (h : V ≤ U) (x y : Γ(L,U)),
    M.presheaf.map (homOfLE h).op (mul U x y) =
      mul V (L.presheaf.map (homOfLE h).op x) (L.presheaf.map (homOfLE h).op y)

namespace SectionProduct
variable (P : SectionProduct L M)

def TrivialOn (U : X.Opens) : Prop :=
  ∃ t : Γ(L,U), TensorFrame.Generator Γ(X,U) t ∧
    TensorFrame.Generator Γ(X,U) (P.mul U t t)

def IsSquare : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∀ V ≤ U, P.TrivialOn V

theorem pure (h : P.TrivialOn U) (z : Γ(M,U)) : ∃ x y, P.mul U x y = z := by
  obtain ⟨t,_,b⟩ := h
  obtain ⟨a,rfl⟩ := b.2 z
  exact ⟨t,a • t,map_smul _ _ _⟩

theorem tensor_bijective (h : P.TrivialOn U) :
    Function.Bijective (TensorProduct.lift (P.mul U)) := by
  obtain ⟨t,b,c⟩ := h
  let e := TensorProduct.congr (TensorFrame.trivialize t b).symm (TensorFrame.trivialize t b).symm
  let j := (e.trans (TensorProduct.lid Γ(X,U) Γ(X,U))).trans
    (TensorFrame.trivialize (P.mul U t t) c)
  have apply (a : Γ(X,U)) : (TensorFrame.trivialize t b).symm (a • t) = a :=
    (TensorFrame.trivialize t b).symm_apply_apply a
  have eq : TensorProduct.lift (P.mul U) = j.toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    obtain ⟨a,rfl⟩ := b.2 x
    obtain ⟨d,rfl⟩ := b.2 y
    rw [TensorProduct.lift.tmul,map_smul (P.mul U),LinearMap.smul_apply,map_smul,smul_smul]
    change _ = (TensorProduct.lid Γ(X,U) Γ(X,U) (e ((a • t) ⊗ₜ[Γ(X,U)] (d • t)))) • P.mul U t t
    unfold e
    rw [TensorProduct.congr_tmul,apply,apply,TensorProduct.lid_tmul]
    rfl
  rw [eq]
  exact j.bijective

def tensor (h : P.TrivialOn U) :
    Γ(L,U) ⊗[Γ(X,U)] Γ(L,U) ≃ₗ[Γ(X,U)] Γ(M,U) :=
  LinearEquiv.ofBijective (TensorProduct.lift (P.mul U)) (P.tensor_bijective h)

theorem tensor_mul (h : P.TrivialOn U) (x y : Γ(L,U)) :
    P.tensor h (x ⊗ₜ[Γ(X,U)] y) = P.mul U x y := rfl

end SectionProduct
end
end ACSP.Inversion.ProjectivePair.Cech
