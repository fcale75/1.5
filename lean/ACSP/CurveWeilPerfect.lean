import ACSP.CurveWeilValue

/-! # Nondegeneracy at every prime power for the divisor formula -/
namespace ACSP.Arithmetic.HamiltonSplit.PrimeTate
open Inversion HamiltonCurve Pole
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {w : Omega k}
    {p : ℕ} [Fact p.Prime] (T : PrimeTate w p)
local notation "V" => Fin 2 → ℚ_[p]
local notation "O" => PadicInt.subring p

def polynomialWeil (odd : Odd p) : CurveWeil T :=
  T.sectionWeil (polynomialSections k p odd) odd

theorem polynomial_test (odd : Odd p) {n : ℕ} {P : Points k} (hp : p^n • P = 0)
    (y : V) (hy : IntegralRow O y) (c : Additive kˣ) :
    divisorValue (p^n) P (T.division y n) c ↔ c = (T.polynomialWeil odd).test y hy P := by
  obtain ⟨x,_,rfl⟩ := T.division_surj odd n P hp
  rw [value_level odd hp (T.division_killed hy n),polynomialWeil,division,
    T.sectionWeil_test _ odd _ _ hy n hp]

include T in
theorem detects (odd : Odd p) {n : ℕ} {P : Points k} (hp : p^n • P = 0)
    (trivial : ∀ Q : Points k, p^n • Q = 0 → divisorValue (p^n) P Q 0) : P = 0 := by
  obtain ⟨a,_,rfl⟩ := T.division_surj odd n P hp
  have nz : (p : k) ≠ 0 := by
    obtain ⟨t,e⟩ := odd
    rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,CharTwo.two_eq_zero,
      zero_mul,zero_add]
    exact one_ne_zero
  let W := T.polynomialWeil odd
  let x := ((p : ℚ_[p])^n)⁻¹ • a
  change T.point x = 0
  apply (T.kernel x).mpr
  apply ((W.plane nz).perfect x).mp
  intro y hy
  have e := (T.polynomial_test odd hp y hy 0).mp (trivial _ (T.division_killed hy n))
  change 0 = W.test y hy (T.point x) at e
  rw [W.plane_eq nz] at e
  exact (rationalCharacter_kernel p nz _).mp (congrArg Additive.toMul e.symm)

theorem divisor_perfect (odd : Odd p) {n : ℕ} {P : Points k} (hp : p^n • P = 0)
    (trivial : ∀ Q : Points k, p^n • Q = 0 → divisorValue (p^n) P Q 0) : P = 0 :=
  detects (DivisionBasis.all_primes (has_omega k).some p odd) odd hp trivial

end
end ACSP.Arithmetic.HamiltonSplit.PrimeTate
