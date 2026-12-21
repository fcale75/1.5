import ACSP.AlbertPlaneColumns

/-! # Norms of the two entries of the last column -/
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


theorem column_unit (g : G) (diff : g.val (e 0 - e 1) = e 0 - e 1)
    (i : Fin 3) (hi : i ≠ 2) (a : D)
    (im : g.val (offIn i 2 hi 1) = offIn i 2 hi (C.incl a)) :
    star a * a = 1 := by
  have ax := diff_axes g diff
  have sq1 : sq (offIn i 2 hi 1 : J) = d.val⁻¹ • (e i + e 2) := by
    apply Subtype.ext
    simp only [sq,Submodule.coe_smul_of_tower,Submodule.coe_add,e_val,off_val]
    ext j k
    fin_cases i <;> first | exact (hi rfl).elim | fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,lower,weights]
  have t := g.property (offIn i 2 hi 1)
  rw [im,sq1,map_smul,map_add,ax,ax] at t
  have h := congrArg (fun x : J => x.val 2 2) t
  have r : d.val⁻¹ • (1:O) = d.val⁻¹ • (star (C.incl a) * C.incl a) := by
    simp only [sq,Submodule.coe_smul_of_tower,Submodule.coe_add,e_val,off_val] at h
    fin_cases i <;> first | exact (hi rfl).elim | simpa [Matrix.mul_apply,Fin.sum_univ_succ,lower,weights,smul_mul_assoc] using h
  apply incl_injective C
  rw [← C.incl_mul,← C.incl_star,C.incl_one]
  exact (smul_right_injective O (inv_ne_zero d.ne_zero) r).symm

end
end ACSP.Cayley.Double.Corner
