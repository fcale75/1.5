import ACSP.SmallIsometries
import ACSP.SelectPlane

/-!
# A local division pair in the doubling coordinates

The elements i,j in the first summand have orthogonal imaginary
parts with squares the two parameters of the quaternion algebra.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : F}

variable {O : Type} [NonAssocRing O] [Module F O] [StarRing O]
namespace Coordinates
variable (C : Coordinates F D O)

def incl : D →ₗ[F] O where
  toFun z := C.pair.symm (z,0)
  map_add' x y := by
    change C.pair.symm (x+y,0) = C.pair.symm (x,0) + C.pair.symm (y,0)
    rw [← map_add]
    simp
  map_smul' a x := by
    change C.pair.symm (a • x,0) = a • C.pair.symm (x,0)
    rw [← map_smul]
    simp

theorem pair_incl (x : D) : C.pair (C.incl x) = (x,0) := C.pair.apply_symm_apply _

theorem incl_one : C.incl 1 = 1 := C.pair.injective ((C.pair_incl 1).trans C.unit.symm)

theorem incl_star (x : D) : star (C.incl x) = C.incl (star x) := by
  apply C.pair.injective
  rw [C.conj,C.pair_incl,C.pair_incl,neg_zero]

theorem incl_mul (x y : D) : C.incl x * C.incl y = C.incl (x * y) := by
  apply C.pair.injective
  simp [C.mul,C.pair_incl]

variable [CharZero F] [Nontrivial O] [IsScalarTower F O O] [SMulCommClass F O O]
    (M : Composition F O)

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem pure_of_neg {x : O} (e : star x = -x) : M.pure x = x := by
  have t := M.trace x
  rw [e,add_neg_cancel] at t
  have r : M.re x = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp t.symm).resolve_right one_ne_zero)).resolve_left two_ne_zero
  rw [Composition.pure,r,zero_smul,sub_zero]

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem norm_of_square {x : O} {a : F} (hx : star x = -x)
    (sq : x * x = a • (1 : O)) : -M.norm x = a :=
  smul_left_injective F (one_ne_zero : (1 : O) ≠ 0) ((M.square hx).symm.trans sq)

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem pair_division {x y : O} (hx : star x = -x) (hy : star y = -y)
    (anti : x * y + y * x = 0) (sq : x * x = B.a • (1 : O)) (sq' : y * y = B.b • (1 : O))
    (na : B.a ≠ 0) (nb : B.b ≠ 0) (div : NoZeroDivisors ℍ[F,B.a,B.b]) :
    M.division x y := by
  have u := norm_of_square M hx sq
  have v := norm_of_square M hy sq'
  have c := M.cross hx hy
  rw [anti] at c
  have e : M.norm x + M.norm y - M.norm (x+y) = 0 :=
    (smul_eq_zero.mp c.symm).resolve_right one_ne_zero
  have f : M.second x y = y := by
    rw [Composition.second,Composition.coefficient,pure_of_neg M hx,pure_of_neg M hy,e,
      zero_div,zero_smul,add_zero]
  rw [Composition.division,f,pure_of_neg M hx,u,v]
  exact ⟨neg_ne_zero.mp (u.symm ▸ na),neg_ne_zero.mp (v.symm ▸ nb),div⟩

omit [IsScalarTower F O O] [SMulCommClass F O O] in
include B in
theorem exists_pair [NoZeroDivisors D] : ∃ u v : D, M.division (C.incl u) (C.incl v) := by
  let i : ℍ[F,B.a,B.b] := ⟨0,1,0,0⟩
  let j : ℍ[F,B.a,B.b] := ⟨0,0,1,0⟩
  have div : NoZeroDivisors ℍ[F,B.a,B.b] :=
    B.equiv.symm.injective.noZeroDivisors _ (map_zero _) (map_mul _)
  have ii : i*i = B.a • (1 : ℍ[F,B.a,B.b]) := by ext <;> simp [i]
  have jj : j*j = B.b • (1 : ℍ[F,B.a,B.b]) := by ext <;> simp [j]
  have nz (x : ℍ[F,B.a,B.b]) (n : x ≠ 0) {c : F} (e : x*x = c • 1) : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at e
    exact (mul_ne_zero n n) e
  have ni : i ≠ 0 := by intro e; have z := congrArg imI e; simp [i] at z
  have nj : j ≠ 0 := by intro e; have z := congrArg imJ e; simp [j] at z
  refine ⟨B.equiv.symm i,B.equiv.symm j,pair_division B M ?_ ?_ ?_ ?_ ?_
    (nz i ni ii) (nz j nj jj) div⟩
  · rw [C.incl_star,← map_neg]
    apply congrArg C.incl
    apply B.equiv.injective
    rw [B.conj,map_neg,B.equiv.apply_symm_apply]
    ext <;> simp [i]
  · rw [C.incl_star,← map_neg]
    apply congrArg C.incl
    apply B.equiv.injective
    rw [B.conj,map_neg,B.equiv.apply_symm_apply]
    ext <;> simp [j]
  · have e : i*j + j*i = 0 := by ext <;> simp [i,j]
    rw [C.incl_mul,C.incl_mul,← map_add,← map_mul,← map_mul,← map_add,e,map_zero,map_zero]
  · rw [C.incl_mul,← map_mul,ii,map_smul,map_one,map_smul,C.incl_one]
  · rw [C.incl_mul,← map_mul,jj,map_smul,map_one,map_smul,C.incl_one]

end Coordinates
end
end ACSP.Cayley.Double
