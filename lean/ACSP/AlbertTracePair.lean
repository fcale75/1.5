import ACSP.QuaternionSandwich

/-! # Trace pairings on the orbit of the third idempotent -/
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

def matrixTrace : J →ₗ[K] K := axisOut M 0 + axisOut M 1 + axisOut M 2

def pairing (x : J) : J →ₗ[K] K := (matrixTrace M).comp (jordanLeft x)

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem pairing_val (x y : J) :
    pairing M x y = matrixTrace M (jordan x y) := by
  rw [pairing,LinearMap.comp_apply,left_apply]

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem pairing_symm (x y : J) : pairing M x y = pairing M y x := by
  rw [pairing_val,jordan_symm,pairing_val]

omit [CompleteSpace K] in
theorem pairing_preserved (g : G) (x y : J) :
    pairing M (g.val x) (g.val y) = pairing M x y := by
  rw [pairing_val,pairing_val,← preserve]
  exact trace_preserved M g _

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem pairing_axis (x : J) : pairing M (e 2) x = M.re (x.val 2 2) := by
  rw [pairing_val]
  let y := jordan (e 2) x
  change M.re (y.val 0 0) + M.re (y.val 1 1) + M.re (y.val 2 2) = _
  have rz : M.re 0 = 0 := by simpa using scalar_re M 0
  have eq : y.val 2 2 = x.val 2 2 := by
    simp only [y,jordan_apply,e_val,Matrix.smul_apply,Matrix.add_apply,
      mul_single_apply_same,single_mul_apply_same,one_mul,mul_one,← two_smul K,
      inv_smul_smul₀ (two_ne_zero : (2:K) ≠ 0)]
  rw [eq]
  simp [y,jordan_apply,e_val,Matrix.mul_apply,rz]

set_option maxHeartbeats 650000 in
omit [CompleteSpace K] [FiniteDimensional K O] in
theorem pairing_off_ne (i j : Fin 3) (ne : i ≠ j) :
    let u := (offIn i j ne 1 : J)
    pairing M u u ≠ 0 := by
  intro u
  rw [pairing_val,jordan_self]
  let a := (W j : K)⁻¹ * (W i : K)
  have na := mul_ne_zero (inv_ne_zero (W j).ne_zero) (W i).ne_zero
  have sqr : sq u = a • (e i + e j) := by
    apply Subtype.ext
    simp only [u,sq,off_val,lower,star_one,smul_smul,e_val,Submodule.coe_smul_of_tower,Submodule.coe_add]
    rw [add_mul,mul_add,mul_add,single_mul_single_of_ne _ _ _ _ ne.symm _,single_mul_single_of_ne _ _ _ _ ne _,
      single_mul_single_same,single_mul_single_same,one_mul,mul_one,zero_add,add_zero,
      smul_add,Matrix.smul_single,Matrix.smul_single]
  have tr (l : Fin 3) : matrixTrace M (e l) = 1 := by
    change M.re ((e l).val 0 0) + M.re ((e l).val 1 1) + M.re ((e l).val 2 2) = 1
    have rz : M.re 0 = 0 := by simpa using scalar_re M 0
    fin_cases l <;> simp [e_val,rz,M.re_unit]
  rw [sqr,map_smul,map_add,tr,tr,smul_eq_mul,one_add_one_eq_two]
  exact mul_ne_zero na two_ne_zero

end
end ACSP.Cayley.Double.Corner

