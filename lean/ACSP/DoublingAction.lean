import ACSP.QuaternionPlaces
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A direct action of the quaternionic group in the doubling model

A point of the Albert algebra is represented by a Hermitian matrix A
and a quaternionic column u. The group acts by conjugation on A and
by its defining representation on u. The square formula uses only
the trace, multiplication and the rank-one operator u u* h.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D)

abbrev Mat (D : Type) := Matrix (Fin 3) (Fin 3) D
abbrev Col (D : Type) := Fin 3 → D

def real : D →ₗ[F] F := (reₗ B.a 0 B.b).comp B.equiv.toLinearMap

def tr (A : Mat D) : F := ∑ i, real B (A i i)

theorem real_mul (x y : D) : (B.equiv (x * y)).re = (B.equiv (y * x)).re := by
  rw [map_mul,map_mul,QuaternionAlgebra.re_mul,QuaternionAlgebra.re_mul]
  ring

theorem trace_mul (X Y : Mat D) : tr B (X * Y) = tr B (Y * X) := by
  simp only [tr,Matrix.mul_apply,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => real_mul B _ _

def conjugate (g : (Mat D)ˣ) (A : Mat D) : Mat D := g.val * A * g.inv

def rankOne (h : Mat D) (u : Col D) : Mat D := vecMulVec u (star u) * h

def square (h : Mat D) (c : F) (z : Mat D × Col D) : Mat D × Col D :=
  let A := z.1
  let u := z.2
  let R := rankOne h u
  (A * A + c • (R - tr B R • (1 : Mat D)), tr B A • u - A *ᵥ u)

def act (g : (Mat D)ˣ) (z : Mat D × Col D) : Mat D × Col D :=
  (conjugate g z.1,g.val *ᵥ z.2)

theorem invariant (g : (Mat D)ˣ) (A : Mat D) : tr B (conjugate g A) = tr B A := by
  rw [conjugate,trace_mul,← Matrix.mul_assoc,g.inv_val,Matrix.one_mul]

theorem conjugate_rank {h : Mat D} {g : (Mat D)ˣ} (hg : g.valᴴ * h * g.val = h) (u : Col D) :
    rankOne h (g.val *ᵥ u) = conjugate g (rankOne h u) := by
  have eq := congrArg (fun x => x * g.inv) hg
  rw [Matrix.mul_assoc _ g.val,g.val_inv,Matrix.mul_one] at eq
  rw [rankOne,star_mulVec,conjugate,rankOne,← vecMulVec_mul,← mul_vecMulVec,
    Matrix.mul_assoc _ g.valᴴ,eq,← Matrix.mul_assoc,← Matrix.mul_assoc]

omit [StarRing D] in
theorem conjugate_mul (g : (Mat D)ˣ) (A B : Mat D) :
    conjugate g (A * B) = conjugate g A * conjugate g B := by
  simp only [conjugate,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc g.inv g.val,g.inv_val,Matrix.one_mul]

omit [StarRing D] in
theorem conjugate_vec (g : (Mat D)ˣ) (A : Mat D) (u : Col D) :
    conjugate g A *ᵥ (g.val *ᵥ u) = g.val *ᵥ (A *ᵥ u) := by
  rw [conjugate,mulVec_mulVec,Matrix.mul_assoc,g.inv_val,Matrix.mul_one,mulVec_mulVec]

omit [StarRing D] in
theorem conjugate_add (g : (Mat D)ˣ) (A B : Mat D) :
    conjugate g (A + B) = conjugate g A + conjugate g B := by
  rw [conjugate,Matrix.mul_add,Matrix.add_mul]; rfl

omit [StarRing D] in
theorem conjugate_sub (g : (Mat D)ˣ) (A B : Mat D) :
    conjugate g (A - B) = conjugate g A - conjugate g B := by
  rw [conjugate,Matrix.mul_sub,Matrix.sub_mul]; rfl

omit [StarRing D] in
theorem conjugate_smul (g : (Mat D)ˣ) (a : F) (A : Mat D) :
    conjugate g (a • A) = a • conjugate g A := by
  rw [conjugate,Matrix.mul_smul,Matrix.smul_mul]; rfl

omit [StarRing D] in
theorem conjugate_one (g : (Mat D)ˣ) : conjugate g 1 = 1 := by
  rw [conjugate,Matrix.mul_one,g.val_inv]

theorem act_square {h : Mat D} {g : (Mat D)ˣ} (hg : g.valᴴ * h * g.val = h)
    (c : F) (z : Mat D × Col D) :
    act g (square B h c z) = square B h c (act g z) := by
  simp only [act,square,conjugate_rank hg,invariant,conjugate_add,conjugate_smul,
    conjugate_sub,conjugate_one,conjugate_mul,conjugate_vec,mulVec_sub,mulVec_smul]

theorem act_hermitian {h : Mat D} {g : (Mat D)ˣ} (hg : g.valᴴ * h * g.val = h)
    {A : Mat D} (ha : Aᴴ * h = h * A) :
    (conjugate g A)ᴴ * h = h * conjugate g A := by
  have eq := congrArg (fun x => x * g.inv) hg
  rw [Matrix.mul_assoc _ g.val,g.val_inv,Matrix.mul_one] at eq
  have rev := congrArg (fun x => g.invᴴ * x) hg
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,g.val_inv,conjTranspose_one,
    Matrix.one_mul] at rev
  rw [conjugate,conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,eq,
    ← Matrix.mul_assoc Aᴴ,ha,← Matrix.mul_assoc,← Matrix.mul_assoc,← rev]
  simp only [Matrix.mul_assoc]

end
end ACSP.Cayley.Double
