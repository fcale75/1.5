import ACSP.CurveDivisorPullback

/-! # The p-primary component of a point of the elliptic curve -/
namespace ACSP.Arithmetic.HamiltonSplit.PrimeTate
open Inversion HamiltonCurve Pole
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {w : Omega k}
    {p : ℕ} [Fact p.Prime] (T : PrimeTate w p)

omit [IsAlgClosed k] in
theorem primary_split :
    ∃ f : Points k →+ T.point.range, ∀ x : T.point.range, f x.val = x := by
  have d : DivisibleBy T.point.range ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn x
    obtain ⟨a,ha⟩ := x.property
    let b := (n : ℚ_[p])⁻¹ • a
    refine ⟨⟨T.point b,⟨b,rfl⟩⟩,Subtype.ext ?_⟩
    change n • T.point b = x.val
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[p],smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn),ha])
  let _ := AddGroup.divisibleByIntOfDivisibleByNat T.point.range
  have : Module.Injective ℤ T.point.range := (Module.Baer.of_divisible _).injective
  obtain ⟨f,hf⟩ := Module.Injective.out T.point.range.subtype.toIntLinearMap
    (show Function.Injective T.point.range.subtype from Subtype.val_injective)
    (LinearMap.id : T.point.range →ₗ[ℤ] T.point.range)
  exact ⟨f.toAddMonoidHom,hf⟩

def primary : Points k →+ T.point.range := T.primary_split.choose

theorem primary_eq (odd : Odd p) {n : ℕ} {x : Points k} (h : p^n • x = 0) :
    (T.primary x).val = x := by
  obtain ⟨y,_,e⟩ := T.division_surj odd n x h
  let z : T.point.range := ⟨x,⟨_,e⟩⟩
  exact congrArg Subtype.val (T.primary_split.choose_spec z)

omit [IsAlgClosed k] in
theorem primary_other {l n : ℕ} (hl : l.Prime) (ne : p ≠ l)
    {x : Points k} (h : l^n • x = 0) : T.primary x = 0 := by
  obtain ⟨m,hm⟩ := T.range_killed (T.primary x)
  have a : p^m • T.primary x = 0 := Subtype.ext hm
  have b : l^n • T.primary x = 0 := by rw [← map_nsmul,h,map_zero]
  have co := ((Nat.coprime_primes (Fact.out : p.Prime) hl).mpr ne).pow m n
  have dvd : addOrderOf (T.primary x) ∣ 1 := by
    rw [← co.gcd_eq_one]
    exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero a) (addOrderOf_dvd_of_nsmul_eq_zero b)
  simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd)

end
end ACSP.Arithmetic.HamiltonSplit.PrimeTate
