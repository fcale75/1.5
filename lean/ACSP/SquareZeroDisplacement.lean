import ACSP.SquareZeroFactor
import Mathlib.Algebra.CharP.Two

/-! # Two displacements and their sum on an affine chart -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A R : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (I : Ideal A)
set_option maxHeartbeats 1800000
variable (a b : R →ₐ[k] A)
    (eq : (Ideal.Quotient.mkₐ k I).comp a = (Ideal.Quotient.mkₐ k I).comp b)

def mix (eq : (Ideal.Quotient.mkₐ k I).comp a = (Ideal.Quotient.mkₐ k I).comp b)
    (f : Fin 3 → Bool) : R →ₐ[k] triples k I :=
  (AlgHom.pi (fun i => if f i then a else b)).codRestrict (triples k I) (by
    intro z i
    have e : Ideal.Quotient.mk I (a z) = Ideal.Quotient.mk I (b z) := DFunLike.congr_fun eq z
    change Ideal.Quotient.mk I ((if f i then a else b) z) =
      Ideal.Quotient.mk I ((if f 1 then a else b) z)
    split <;> split <;> first | rfl | exact e | exact e.symm)

theorem proj_mix (f : Fin 3 → Bool) (i : Fin 3) :
    (proj k I i).comp (mix I a b eq f) = if f i then a else b := by
  apply AlgHom.ext
  intro z
  rfl

variable (sq : I^2 = ⊥)
theorem first_mix :
    (combine k I sq).comp (mix I a b eq ![true,false,false]) = a := by
  apply AlgHom.ext
  intro z
  change a z - b z + b z = a z
  exact sub_add_cancel _ _

theorem last_mix :
    (combine k I sq).comp (mix I a b eq ![false,false,true]) = a := by
  apply AlgHom.ext
  intro z
  change b z - b z + a z = a z
  rw [sub_self,zero_add]

theorem both_mix [CharP k 2] :
    (combine k I sq).comp (mix I a b eq ![true,false,true]) = b := by
  apply AlgHom.ext
  intro z
  change a z - b z + a z = b z
  have two : (2:A) = 0 := by
    rw [← map_ofNat (algebraMap k A) 2,CharTwo.two_eq_zero,map_zero]
  linear_combination (a z - b z) * two

end
end ACSP.Inversion.SquareZero
