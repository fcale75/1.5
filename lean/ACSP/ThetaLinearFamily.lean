import ACSP.ThetaMatrixCenter
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # A representation of the theta group with central character one

A representation on V assigns operators on A ⊗ V to the A-points,
naturally in A. The matrix and its specialization are consequences
of the action on vectors. -/
namespace ACSP.Inversion.ThetaScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct KernelCoordinates
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ]
    (H : ThetaScheme φ) (D : KernelCoordinates φ)
local notation "R₂" => D.R ⊗[k] D.R
variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
variable {V J : Type} [AddCommGroup V] [Module k V] [Fintype J] [DecidableEq J]
open Module Matrix
local notation "Vₐ" => A ⊗[k] V

structure LinearFamily (V : Type) [AddCommGroup V] [Module k V] where
  act : ∀ (A : Type) [CommRing A] [Algebra k A],
    (base k A ⟶ H.T) →* Module.End A (A ⊗[k] V)
  scalar : ∀ (A : Type) [CommRing A] [Algebra k A] (a : Aˣ),
    act A (H.scalar A a) = a.val • 1
  natural : ∀ {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (i : A →ₐ[k] B) (x : base k A ⟶ H.T) (v : V),
    act B (H.pull i x) (1 ⊗ₜ[k] v) =
      i.toLinearMap.rTensor V (act A x (1 ⊗ₜ[k] v))

namespace LinearFamily
variable {H} (W : H.LinearFamily V) (b : Basis J k V)

omit [Fintype J] [DecidableEq J] in
theorem repr_map (i : A →ₐ[k] B) (z : Vₐ) (j : J) :
    (b.baseChange B).repr (i.toLinearMap.rTensor V z) j =
      i ((b.baseChange A).repr z j) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,hx,hy,map_add]
  | tmul x y =>
    rw [LinearMap.rTensor_tmul,Basis.baseChange_repr_tmul,Basis.baseChange_repr_tmul]
    exact (map_smul i.toLinearMap _ _).symm

theorem matrix_baseChange (A : Type) [CommRing A] [Algebra k A] (q : Module.End k V) :
    LinearMap.toMatrixAlgEquiv (b.baseChange A) (q.baseChange A) =
      (LinearMap.toMatrixAlgEquiv b q).map (algebraMap k A) := by
  ext i j
  change LinearMap.toMatrix _ _ _ _ _ = algebraMap k A (LinearMap.toMatrix _ _ _ _ _)
  simp [LinearMap.toMatrix_apply,← Algebra.algebraMap_eq_smul_one]

def matrices (A : Type) [CommRing A] [Algebra k A] :
    (base k A ⟶ H.T) →* Matrix J J A :=
  (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toAlgHom.toMonoidHom.comp (W.act A)

omit [IsMonHom φ]

theorem matrix_pull (i : A →ₐ[k] B) (x : base k A ⟶ H.T) :
    W.matrices b B (H.pull i x) = (W.matrices b A x).map i := by
  ext r s
  change LinearMap.toMatrix (b.baseChange B) (b.baseChange B) (W.act B _) r s =
    i (LinearMap.toMatrix (b.baseChange A) (b.baseChange A) (W.act A _) r s)
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,Basis.baseChange_apply,
    Basis.baseChange_apply,W.natural,repr_map]

theorem matrix_scalar (a : Aˣ) :
    W.matrices b A (H.scalar A a) = a.val • (1 : Matrix J J A) := by
  change LinearMap.toMatrixAlgEquiv (b.baseChange A) (W.act A _) = _
  rw [W.scalar,map_smul,map_one]

theorem invertible (x : base k A ⟶ H.T) : IsUnit (W.matrices b A x) :=
  (Group.isUnit x).map (W.matrices b A)

end LinearFamily
end
end ACSP.Inversion.ThetaScheme
