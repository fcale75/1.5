import ACSP.AlbertPlaneColumns

/-! # Generators of the Albert algebra from a quaternion complement -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "X" => (offIn 0 1 (by decide) : O →ₗ[F] J)
local notation "Y" => (offIn 1 2 (by decide) : O →ₗ[F] J)
local notation "Z" => (offIn 0 2 (by decide) : O →ₗ[F] J)


open Hermitian
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (C : Coordinates F D O) (B : QuaternionModel F D)
local notation "p" => second C


theorem cross_column (x : O) : twiceLeft (Z x) (Y 1) = (d.val)⁻¹ • X x := by
  apply Subtype.ext
  rw [twiceLeft_apply,Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [off_val] <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,lower,weights,mul_smul_comm]

variable [Nontrivial O] (M : Composition F O)

omit [CharZero F] in
theorem parameter_nonzero (ani : ∀ x : O, x ≠ 0 → M.norm x ≠ 0) : C.c ≠ 0 := by
  have ne : p 1 ≠ 0 := by
    intro h
    have t := pair_second C 1
    rw [h,map_zero] at t
    exact one_ne_zero (congrArg Prod.snd t.symm)
  intro z
  have nz := mul_ne_zero (ani _ ne) (ani _ ne)
  rw [← M.norm_mul,second_product,z,zero_smul,map_zero] at nz
  exact nz (by simpa using M.norm_smul 0 0)

include M in
theorem generators (nc : C.c ≠ 0) (g : G)
    (diff : g.val (e 0 - e 1) = e 0 - e 1) (fix : ∀ a, g.val (X (p a)) = X (p a))
    (fy : g.val (Y 1) = Y 1) (fz : g.val (Z 1) = Z 1) : g = 1 := by
  have step (x y : O) (fx : g.val (X x) = X x) (hy : g.val (Y y) = Y y) :
      g.val (Z (x*y)) = Z (x*y) := by rw [← product,twice,fx,hy]
  have back (a : D) (z : O) (hz : g.val (Z z) = Z z) :
      g.val (Y (p a * z)) = Y (p a * z) := by
    have h := twice g (X (p a)) (Z z)
    rw [fix,hz,reverse_product,second_conj,neg_mul,map_neg,map_neg,neg_inj] at h
    exact h
  have zp (a : D) : g.val (Z (p a)) = Z (p a) := by simpa using step _ _ (fix a) fy
  have yp (a : D) : g.val (Y (p a)) = Y (p a) := by simpa using back a _ fz
  have decomp (x : O) : x = p (C.c⁻¹ • (C.pair x).1) * p 1 + p (C.pair x).2 := by
    rw [second_product,star_one,one_mul,smul_inv_smul₀ nc]
    apply C.pair.injective
    simp [map_add,C.pair_incl,pair_second]
  have zz (x : O) : g.val (Z x) = Z x := by
    rw [decomp x,map_add,map_add,step _ _ (fix _) (yp 1),zp]
  have yy (x : O) : g.val (Y x) = Y x := by
    rw [decomp x,map_add,map_add,back _ _ (zp 1),yp]
  have xx (x : O) : g.val (X x) = X x := by
    have t := twice g (Z x) (Y 1)
    rw [zz,fy,cross_column,map_smul] at t
    exact smul_right_injective J (inv_ne_zero d.ne_zero) t
  have ax (i : Fin 3) (a : F) : g.val (axisIn i a) = axisIn i a := by
    have h : (axisIn i a : J) = a • e i := by rw [← map_smul,smul_eq_mul,mul_one]
    rw [h,map_smul,diff_axes g diff]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro u
  change g.val u = u
  have de := LinearMap.congr_fun (decompose (h := weights d) (S := S) M) u
  rw [LinearMap.id_apply] at de
  rw [de]
  simp only [LinearMap.add_apply,LinearMap.comp_apply,map_add,ax,xx,yy,zz]

end
end ACSP.Cayley.Double.Corner
