import ACSP.PrincipalSymbol

/-! # The symbol is determined by one circle value -/
namespace ACSP.Sp.RankOne
open Picard Picard.Sim IsLocalRing Kernel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [Fintype I] [DecidableEq I] (i : I)
    [MeasurableSpace (GroupSp I ℚ_[p])] (z : BorelKernel (1 : Unit →* GroupSp I ℚ_[p]))
local notation "S" => symbol i z
local notation "U" => units p
local notation "P" => primeUnit p

variable [BorelSpace (GroupSp I ℚ_[p])]

omit [BorelSpace (GroupSp I ℚ_[p])] in
theorem zero_zpow (hp : p ≠ 2) (a b : ℚ_[p]ˣ) (h : S a b = 0) (n : ℤ) :
    S a (b^n) = 0 := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,symbol_pow i z hp,h,smul_zero]
  | negSucc n =>
    have e := symbol_mul_right i z hp a (b^(n+1)) (b^(n+1))⁻¹
    rw [mul_inv_cancel,(symbol_normalized i z a).2,symbol_pow i z hp,h,smul_zero,zero_add] at e
    rw [zpow_negSucc]
    exact e.symm

omit [BorelSpace (GroupSp I ℚ_[p])] in
theorem zero_row (hp : p ≠ 2) (a : ℚ_[p]ˣ)
    (π : S a P = 0) (un : ∀ u, S a (U u) = 0) (b : ℚ_[p]ˣ) : S a b = 0 := by
  obtain ⟨u,n,rfl⟩ := decompose_padic b
  rw [symbol_mul_right i z hp,un,zero_zpow i z hp a P π,zero_add]

theorem generator_zero (hp : p ≠ 2) {g : ℤ_[p]ˣ} (gen : ∀ n, g ∈ generators p n)
    (zero : S P (U g) = 0) : symbol i z = 0 := by
  have un (u : ℤ_[p]ˣ) : S P (U u) = 0 := by
    apply closed_powers gen («S» := {a | S P (U a) = 0})
      (isClosed_eq (unit_continuous i z hp _) continuous_const) _ u
    intro n
    change S P (U (g^n)) = 0
    rw [map_pow,symbol_pow i z hp,zero,smul_zero]
  have diag : S P P = 0 := by
    have e := symbol_neg i z P 1
    have f : -P = P * U (-1) := by
      have r : U (-1) = -1 := Units.ext (by
        change ((((-1 : ℤ_[p]ˣ).val) : ℤ_[p]) : ℚ_[p]) = (-1 : ℚ_[p]ˣ).val
        simp)
      rw [r,mul_neg,mul_one]
    rw [mul_one,(symbol_normalized i z _).2,f,symbol_mul_right i z hp,un,add_zero] at e
    exact e.symm
  have row := zero_row i z hp P diag un
  have unit (u : ℤ_[p]ˣ) (a : ℚ_[p]ˣ) : S (U u) a = 0 := by
    apply zero_row i z hp _ _ (symbol_units i z hp u) a
    rw [symbol_skew i z hp,row,neg_zero]
  funext a b
  change S a b = 0
  apply zero_row i z hp a _ _ b
  · rw [symbol_skew i z hp,row,neg_zero]
  intro u
  rw [symbol_skew i z hp,unit,neg_zero]

end
end ACSP.Sp.RankOne

