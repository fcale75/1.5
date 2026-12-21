import ACSP.FirstSpaceOperators
import ACSP.ThetaFamilyMatrix

/-! # The matrix of a theta lift on the cohomology of a base change

All compatibility conditions on the lifts concern maps of sheaves.
We use the same basis over each algebra via flat base change. -/
namespace ACSP.Inversion.ThetaScheme
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] {H : ThetaScheme φ}
    {C : FirstSpace k} {V : Type} [AddCommGroup V] [Module k V] {j : V ≃ₗ[k] C.H1}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {U : BaseChange j A} {W : BaseChange j B}
    {J : Type} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1000000

structure BundlePoints (H : ThetaScheme φ) (U : BaseChange j A) where
  lift : (base k A ⟶ H.T) → U.Operator
  mul : ∀ x y, Map.composite (lift y).m (lift x).m (lift (x*y)).m
  central : ∀ a : Aˣ, (lift (H.scalar A a)).m =
    Map.vertical (C := U.space) (U.P.multiply a.val)

namespace BundlePoints
variable (P : H.BundlePoints U) (Q : H.BundlePoints W) (b : Basis J k V)

def action : (base k A ⟶ H.T) →* Module.End A (A ⊗[k] V) where
  toFun x := (P.lift x).act
  map_one' := by
    have e := (P.lift (H.scalar A 1)).scalar 1 (P.central 1)
    simpa using e
  map_mul' x y := (P.lift x).product _ _ (P.mul x y)

def matrix : (base k A ⟶ H.T) →* Matrix J J A :=
  (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toAlgHom.toMonoidHom.comp P.action

omit [IsMonHom φ] in
theorem scalar (a : Aˣ) :
    P.matrix b (H.scalar A a) = a.val • 1 := by
  change LinearMap.toMatrixAlgEquiv (b.baseChange A) (P.lift _).act = _
  rw [BaseChange.Operator.scalar _ _ (P.central a),map_smul,map_one]

def compatible (i : A →ₐ[k] B) (x : base k A ⟶ H.T) : Prop :=
  ∃ u : Map U.space W.space, u.overRing U.P W.P i ∧ Map.composite U.π u W.π ∧
    Map.square (P.lift x).m u u (Q.lift (H.pull i x)).m

omit [IsMonHom φ] in
theorem specialize (i : A →ₐ[k] B) (x : base k A ⟶ H.T) (h : P.compatible Q i x) :
    Q.matrix b (H.pull i x) = (P.matrix b x).map i := by
  obtain ⟨u,over,triangle,square⟩ := h
  ext r s
  change LinearMap.toMatrix (b.baseChange B) (b.baseChange B) (Q.lift _).act r s =
    i (LinearMap.toMatrix (b.baseChange A) (b.baseChange A) (P.lift x).act r s)
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,Basis.baseChange_apply,
    Basis.baseChange_apply,← LinearFamily.repr_map]
  have e := (P.lift x).specialization _ i u over triangle square (1 ⊗ₜ[k] b s)
  rw [LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one] at e
  rw [e]

end BundlePoints
end
end ACSP.Inversion.ThetaScheme
