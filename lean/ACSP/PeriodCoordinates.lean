import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Removing the logarithm and extending coefficients

The coefficients in a basis of the coefficient extension preserve all
linear equations imposed before extension, even for an infinite family. -/
namespace ACSP.TwoLines.Period
noncomputable section
open Polynomial TensorProduct Module

theorem log_constant {B : Type} [CommRing B] [IsDomain B] [CharZero B]
    (p : B[X]) (h : taylor 1 p = p) : p = C (p.eval 0) := by
  have e (n : ℕ) : p.eval (n : B) = p.eval 0 := by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ,← taylor_eval,h,ih]
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := B))).mono
  rintro _ ⟨n,rfl⟩
  exact (e n).trans (eval_C.symm)

variable {k L V W ι : Type} [Field k] [AddCommGroup L] [Module k L]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [DecidableEq ι] (b : Basis ι k L)

theorem coordinate_map (f : V →ₗ[k] W) (t : V ⊗[k] L) (i : ι) :
    equivFinsuppOfBasisRight b (f.rTensor L t) i =
      f (equivFinsuppOfBasisRight b t i) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [LinearMap.rTensor_tmul,equivFinsuppOfBasisRight_apply_tmul_apply,
      equivFinsuppOfBasisRight_apply_tmul_apply,map_smul]
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]

theorem coordinate_sum (t : V ⊗[k] L) :
    let c := equivFinsuppOfBasisRight b t
    t = ∑ i ∈ c.support, c i ⊗ₜ[k] b i := by
  intro c
  apply (equivFinsuppOfBasisRight b).injective
  rw [map_sum]
  change c = _
  conv => lhs; rw [← Finsupp.sum_single c]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun i _ => ?_
  ext j
  rw [equivFinsuppOfBasisRight_apply_tmul_apply,Basis.repr_self]
  by_cases h : i = j <;> simp [h]

end
end ACSP.TwoLines.Period
