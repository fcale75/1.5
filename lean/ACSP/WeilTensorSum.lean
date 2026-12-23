import ACSP.Constituent
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.DirectSum.Module

/-! # Writing the family of Weil projections as a tensor product embedding

For a parameter c, the projections indexed by its fibre are the coordinates
of the multiplicity space in its standard basis. Only the set of parameters
is assumed finite.
-/
namespace ACSP.Weil
open scoped TensorProduct DirectSum Classical
noncomputable section
variable {k G Y V I C : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
    {ρ : G →* V ≃ₗ[k] V} {ω : C → G →* Y ≃ₗ[k] Y}

def tensorCoeffs (k Y I : Type*) [Field k] [AddCommGroup Y] [Module k Y] :
    (Y ⊗[k] (I →₀ k)) ≃ₗ[k] (I →₀ Y) :=
  TensorProduct.equivFinsuppOfBasisRight Finsupp.basisSingleOne

theorem tensorCoeffs_action (u : Y →ₗ[k] Y) (x : Y ⊗[k] (I →₀ k)) (i : I) :
    tensorCoeffs k Y I (TensorProduct.map u LinearMap.id x) i =
      u (tensorCoeffs k Y I x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul y b => simp [tensorCoeffs]
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]

namespace Coordinates
variable (D : Coordinates I ρ ω)

def component (c : C) : V →ₗ[k] ({i // D.parameter i = c} →₀ Y) where
  toFun x := Finsupp.ofSupportFinite (fun i => D.p i.val x)
    ((D.finite x).preimage Subtype.val_injective.injOn)
  map_add' x y := by
    ext i
    exact map_add (D.p i.val) x y
  map_smul' a x := by
    ext i
    exact map_smul (D.p i.val) a x

def tensor (c : C) : V →ₗ[k] (Y ⊗[k] ({i // D.parameter i = c} →₀ k)) :=
  (tensorCoeffs k Y _).symm.toLinearMap.comp (D.component c)

theorem tensor_apply (c : C) (x : V) (i : {i // D.parameter i = c}) :
    tensorCoeffs k Y _ (D.tensor c x) i = D.p i.val x := by
  unfold tensor
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

variable [Fintype C]
def embedding : V →ₗ[k] ⨁ c : C, Y ⊗[k] ({i // D.parameter i = c} →₀ k) :=
  (DirectSum.linearEquivFunOnFintype k C _).symm.toLinearMap.comp (LinearMap.pi D.tensor)

theorem embedding_apply (x : V) (c : C) : D.embedding x c = D.tensor c x := by
  exact congrFun ((DirectSum.linearEquivFunOnFintype k C
    (fun c => Y ⊗[k] ({i // D.parameter i = c} →₀ k))).apply_symm_apply
    (fun c => D.tensor c x)) c

theorem embedding_injective : Function.Injective D.embedding := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra ne
  obtain ⟨i,hi⟩ := D.detect x ne
  apply hi
  rw [← D.tensor_apply (D.parameter i) x ⟨i,rfl⟩,
    ← D.embedding_apply, hx]
  simp

theorem embedding_equiv (g : G) (x : V) (c : C) :
    D.embedding (ρ g x) c =
      TensorProduct.map (ω c g).toLinearMap LinearMap.id (D.embedding x c) := by
  rw [D.embedding_apply,D.embedding_apply]
  apply (tensorCoeffs k Y _).injective
  ext i
  rw [tensorCoeffs_action, D.tensor_apply, D.tensor_apply, D.equiv, i.property]
  rfl

def reindex {B : Type*} {τ : B → G →* Y ≃ₗ[k] Y}
    (f : C → B) (eq : ∀ c, ω c = τ (f c)) : Coordinates I ρ τ where
  parameter i := f (D.parameter i)
  p := D.p
  equiv i g x := by rw [D.equiv,eq]
  finite := D.finite
  detect := D.detect

end Coordinates
end
end ACSP.Weil
