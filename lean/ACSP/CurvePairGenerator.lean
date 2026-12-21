import ACSP.DualPointTrace

/-! # The quaternion generators preserve the odd Weil pairing -/
namespace ACSP.Arithmetic.HamiltonSplit.PrimeTate
open Inversion HamiltonCurve Pole
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {w : Omega k}
    {p : ℕ} [Fact p.Prime] (T : PrimeTate w p)

open Matrix SplitUnitary
open scoped Matrix
local notation "V" => Fin 2 → ℚ_[p]
local notation "O" => PadicInt.subring p
variable {n : ℕ} (odd : Odd p) {P Q : Points k}
local notation "L" => CurveSections.level (polynomialSections k p odd) n

theorem generator_det {A B : Two ℚ_[p]} (r : RowPair.Relations A B) : A.det = 1 := by
  have tr := r.tr
  have sq := congrArg (fun M => M 0 0) r.first
  simp only [trace_fin_two] at tr
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.neg_apply,Matrix.one_apply_eq] at sq
  rw [Matrix.det_fin_two]
  linear_combination A 0 0 * tr - sq

include T in
theorem generator_pair {A B : Two ℚ_[p]} (r : RowPair.Relations A B)
    (g : AddMonoid.End (Points k)) (action : ∀ y, g (T.point y) = T.point (y ᵥ* A))
    (h : p^n • P = 0) (j : p^n • Q = 0) :
    (L).pair (g P) (g Q) = (L).pair P Q := by
  obtain ⟨a,_,rfl⟩ := T.division_surj odd n P h
  obtain ⟨b,hb,rfl⟩ := T.division_surj odd n Q j
  let x := ((p : ℚ_[p])^n)⁻¹ • a
  have hx : p^n • T.point x = 0 := h
  have hb' : IntegralRow O (b ᵥ* A) := (T.kernel _).mp (by
    rw [← action,(T.kernel b).mpr hb,map_zero])
  have hx' : p^n • T.point (x ᵥ* A) = 0 := by rw [← action,← map_nsmul,hx,map_zero]
  have eq : g (T.division b n) = T.division (b ᵥ* A) n := by
    rw [division,action,smul_vecMul,division]
  change (L).pair (g (T.point x)) _ = (L).pair (T.point x) _
  rw [action,eq,← T.sectionWeil_test _ odd _ _ hb' n hx',
    ← T.sectionWeil_test _ odd _ _ hb n hx,CurveWeil.formula,CurveWeil.formula]
  congr 1
  have d := generator_det r
  rw [det_fin_two] at d
  simp only [vecMul,dotProduct,Fin.sum_univ_two]
  linear_combination (x 0 * b 1 - x 1 * b 0) * d

end
end ACSP.Arithmetic.HamiltonSplit.PrimeTate
