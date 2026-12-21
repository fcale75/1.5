import ACSP.PeriodComponents
import Mathlib.Algebra.Polynomial.Derivative

/-! # Translation for periods killed by the square of monodromy

Choose the sign of the logarithmic variable so that ring monodromy
is d/dX. A period killed by its square is linear in X. -/
namespace ACSP.TwoLines.Period
noncomputable section
open Polynomial TensorProduct Module
attribute [local instance] BasePeriods.ring BasePeriods.domain BasePeriods.charZero
  BasePeriods.alg BasePeriods.add BasePeriods.modW

theorem taylor_linear {B : Type} [CommRing B] [IsDomain B] [CharZero B]
    (p : B[X]) (h : derivative (derivative p) = 0) :
    taylor 1 p = p + derivative p := by
  have d := eq_C_of_derivative_eq_zero h
  let a := (derivative p).coeff 0
  have z : derivative (p - C a * X) = 0 := by
    rw [map_sub,derivative_C_mul_X]
    exact sub_eq_zero.mpr d
  have e := congrArg (taylor 1) (eq_C_of_derivative_eq_zero z)
  rw [map_sub,taylor_C,taylor_mul,taylor_C,taylor_X,map_one,
    ← eq_C_of_derivative_eq_zero z] at e
  rw [d]
  change taylor 1 p = p + C a
  rw [mul_add,mul_one,add_comm (C a * X),← sub_sub,sub_left_inj] at e
  exact sub_eq_iff_eq_add.mp e

namespace BasePeriods
variable {k G L : Type} [Field k] [Field L] [Algebra k L] (P : BasePeriods k G)

def diff : P.B[X] →ₗ[k] P.B[X] := derivative.restrictScalars k

theorem translate (t : P.B[X] ⊗[k] L)
    (h : P.diff.rTensor L (P.diff.rTensor L t) = 0) :
    P.translation.rTensor L t = t + P.diff.rTensor L t := by
  classical
  let b := Module.Free.chooseBasis k L
  apply (equivFinsuppOfBasisRight b).injective
  apply Finsupp.ext
  intro i
  rw [map_add,Finsupp.add_apply,coordinate_map,coordinate_map]
  apply taylor_linear
  change P.diff (P.diff (equivFinsuppOfBasisRight b t i)) = 0
  rw [← coordinate_map,← coordinate_map,h,map_zero,Finsupp.zero_apply]

end BasePeriods

namespace Components
variable {k G L I J : Type} [Field k] [Field L] [Algebra k L]
    {s : I → I} {base : J → I} {R : I → Type} [∀ i, CommRing (R i)]
    [∀ i, Algebra L (R i)]
    {frob : ∀ i, R i →ₐ[L] R (s i)} {shift : ∀ i, R i →ₐ[L] R i}
    {act : ∀ i, G → R i →ₐ[L] R i} {plus : ∀ j, Subalgebra L (R (base j))}
    {P : BasePeriods k G} (E : Components P s base R frob shift act plus)
    (d : ∀ i, R i →ₗ[L] R i)
    (compat : ∀ t i, E.split (P.diff.rTensor L t) i = d i (E.split t i))

include E compat in
theorem translate (i : I) (x : R i) (z : d i (d i x) = 0) :
    shift i x = x + d i x := by
  classical
  obtain ⟨t,ht⟩ := E.split.surjective (Pi.single i x)
  have h : P.diff.rTensor L (P.diff.rTensor L t) = 0 := by
    apply E.split.injective
    funext j
    rw [compat,compat,ht,map_zero,Pi.zero_apply]
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same,z]
    · rw [Pi.single_eq_of_ne hj,map_zero,map_zero]
  have e := E.translation t i
  rw [P.translate t h,map_add,Pi.add_apply,compat,ht,Pi.single_eq_same] at e
  exact e.symm

end Components
end
end ACSP.TwoLines.Period
