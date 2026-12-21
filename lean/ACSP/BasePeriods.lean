import Mathlib.LinearAlgebra.Basis.VectorSpace
import ACSP.PeriodCoordinates

/-! # Scalar inputs before extending the coefficient field

B models the crystalline ring, B[X] the semistable ring and W the
quotient of the de Rham field by filtration zero. The two inputs are
the kernel assertion of the fundamental exact sequence and the
Galois invariants of the semistable ring. -/
namespace ACSP.TwoLines.Period
noncomputable section
open Polynomial TensorProduct Module

structure BasePeriods (k G : Type) [Field k] where
  B : Type
  [ring : CommRing B]
  [domain : IsDomain B]
  [charZero : CharZero B]
  [alg : Algebra k B]
  W : Type
  [add : AddCommGroup W]
  [modW : Module k W]
  dR : B[X] →ₗ[k] W
  φ : B[X] →ₗ[k] B[X]
  galois : G → B[X] →ₗ[k] B[X]
  unramified : Subalgebra k B
  kernel : ∀ b : B, φ (C b) = C b → dR (C b) = 0 →
    ∃ a : k, algebraMap k B a = b
  invariants : ∀ p : B[X], (∀ g : G, galois g p = p) →
    ∃ b ∈ unramified, C b = p

attribute [local instance] BasePeriods.ring BasePeriods.domain BasePeriods.charZero
  BasePeriods.alg BasePeriods.add BasePeriods.modW

namespace BasePeriods
variable {k G L ι : Type} [Field k] [Field L] [Algebra k L] (P : BasePeriods k G)

def translation : P.B[X] →ₗ[k] P.B[X] := (taylor 1).restrictScalars k

theorem intersection (p : P.B[X]) (f : P.φ p = p)
    (s : P.translation p = p) (a : P.dR p = 0) :
    ∃ c : k, c • (1 : P.B[X]) = p := by
  have h := log_constant p s
  rw [h] at f a ⊢
  obtain ⟨c,hc⟩ := P.kernel _ f a
  refine ⟨c,?_⟩
  rw [← hc,Algebra.smul_def,mul_one,Polynomial.algebraMap_apply]

variable [DecidableEq ι] (b : Basis ι k L)

theorem scalar (t : P.B[X] ⊗[k] L)
    (f : P.φ.rTensor L t = t) (s : P.translation.rTensor L t = t)
    (a : P.dR.rTensor L t = 0) : ∃ l : L, (1 : P.B[X]) ⊗ₜ[k] l = t := by
  classical
  let b := Module.Free.chooseBasis k L
  let c := equivFinsuppOfBasisRight b t
  have e (i) : ∃ x : k, x • (1 : P.B[X]) = c i := by
    apply P.intersection
    · unfold c; rw [← coordinate_map b P.φ t i,f]
    · unfold c; rw [← coordinate_map b P.translation t i,s]
    · unfold c; rw [← coordinate_map b P.dR t i,a,map_zero,Finsupp.zero_apply]
  choose x hx using e
  refine ⟨∑ i ∈ c.support, x i • b i,?_⟩
  rw [TensorProduct.tmul_sum]
  refine Eq.trans ?_ (coordinate_sum b t).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.smul_tmul,hx]

theorem fixed_coordinates (t : P.B[X] ⊗[k] L)
    (h : ∀ g, (P.galois g).rTensor L t = t) (i : ι) :
    ∃ x ∈ P.unramified, C x = equivFinsuppOfBasisRight b t i := by
  apply P.invariants
  intro g
  rw [← coordinate_map,h g]

end BasePeriods
end
end ACSP.TwoLines.Period
