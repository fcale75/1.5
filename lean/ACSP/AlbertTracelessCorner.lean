import ACSP.AlbertProperDiagonal

/-! # The traceless part of the upper corner of a primitive idempotent -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module Hermitian
open scoped Matrix Quaternion
noncomputable section
variable {K O : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [Nontrivial O] [FiniteDimensional K O]
    {d : Kˣ} {S : ScalarStar K O} (M : Composition K O)
local notation "G" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "W" => weights d

def tracelessCorner (p : J) : K × O :=
  (M.re (p.val 0 0) - M.re (p.val 1 1),(2:K) • p.val 0 1)

omit [Nontrivial O] [CompleteSpace K] [FiniteDimensional K O] in
theorem corner_decomposition (p : J) :
    p + (coordinate_sign 2).val p =
      block d S (tracelessCorner M p) +
      (M.re (p.val 0 0) + M.re (p.val 1 1)) • (e 0 + e 1) +
      (2 * M.re (p.val 2 2)) • e 2 := by
  apply Subtype.ext
  have bot : star (p.val 0 1) = p.val 1 0 := by simpa [lower,weights] using lower_entry p 0 1
  ext i j
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Matrix.add_apply,
    Matrix.smul_apply,coordinate_formula,block_val,e_val,tracelessCorner]
  fin_cases i <;> fin_cases j <;>
    simp [bot,sub_smul,add_smul,mul_smul,← scalar_entry M,two_smul]
  abel

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem traceless_length (p : J) (pp : p.val * p.val = p.val)
    (tr : M.re (p.val 0 0) + M.re (p.val 1 1) + M.re (p.val 2 2) = 1) :
    form M (tracelessCorner M p) (tracelessCorner M p) =
      (M.re (p.val 0 0) + M.re (p.val 1 1))^2 := by
  have prod := column_product M p.property pp (scalar_entry M p) tr 1 0 0
  have bot : star (p.val 0 1) = p.val 1 0 := by simpa [lower,weights] using lower_entry p 0 1
  have len : M.norm (p.val 0 1) = M.re (p.val 1 1) * M.re (p.val 0 0) := by
    apply smul_left_injective K (one_ne_zero : (1:O) ≠ 0)
    dsimp only
    rw [← M.norm_eq,bot,prod,mul_smul,← scalar_entry M]
  rw [form_self,tracelessCorner,M.norm_smul,len]
  ring

end
end ACSP.Cayley.Double.Corner

