import ACSP.HamiltonLifts
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Division criterion at a place above two

In odd residue degree each nonzero binary norm has even valuation.
The two terms of the quaternion norm cannot cancel in odd ramification
degree. In even ramification degree represent the unit part of -2.
-/
namespace ACSP.LocalHamilton
open IsLocalRing IsDiscreteValuationRing
noncomputable section
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] [CharP (ResidueField R) 2]
    {f : ℕ} (card : Nat.card (ResidueField R) = 2^f)

include card in
theorem factor_binary (odd : Odd f) (x y : R) :
    ∃ a u, IsUnit u ∧ binary x y = a^2 * u ∧ (a = 0 → x = 0 ∧ y = 0) := by
  have unit (z : R) : IsUnit (binary z 1) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [binary_map,map_one]
    exact no_root card odd _
  rcases le_total (addVal R x) (addVal R y) with h|h
  · obtain ⟨z,rfl⟩ := addVal_le_iff_dvd.mp h
    exact ⟨x,binary z 1,unit z,by unfold binary; ring,by simp +contextual⟩
  · obtain ⟨z,rfl⟩ := addVal_le_iff_dvd.mp h
    exact ⟨y,binary z 1,unit z,by unfold binary; ring,by simp +contextual⟩

include card in
theorem binary_even (odd : Odd f) (x y : R) :
    Even (addVal R (binary x y)).toNat ∧ (binary x y = 0 → x = 0 ∧ y = 0) := by
  obtain ⟨a,u,unit,eq,z⟩ := factor_binary card odd x y
  rw [eq,addVal_mul,addVal_eq_zero_iff.mpr unit,add_zero,addVal_pow,nsmul_eq_mul,
    ENat.toNat_mul,ENat.toNat_natCast]
  exact ⟨even_two_mul _,fun h => z (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_right unit.ne_zero))⟩

variable [CharZero R]

include card in
theorem odd_degree (odd : Odd f) (e : Odd (addVal R 2).toNat) : Anisotropic R := by
  intro a b c d eq
  obtain ⟨ev,left⟩ := binary_even card odd a b
  obtain ⟨ev',right⟩ := binary_even card odd c d
  by_cases z : binary c d = 0
  · have h : binary a b = 0 := by simpa [z] using eq
    exact ⟨(left h).1,(left h).2,right z⟩
  have h : binary a b = -1 * (2 * binary c d) := by linear_combination eq
  rw [h,addVal_mul,addVal_eq_zero_iff.mpr isUnit_one.neg,zero_add,addVal_mul,
    ENat.toNat_add (mt addVal_eq_top_iff.mp two_ne_zero) (mt addVal_eq_top_iff.mp z)] at ev
  exact (Nat.not_odd_iff_even.mpr ev (e.add_even ev')).elim

variable [HenselianRing R (maximalIdeal R)]

theorem even_ramification (e : Even (addVal R 2).toNat) : ¬ Anisotropic R := by
  obtain ⟨π,hπ⟩ := exists_irreducible R
  obtain ⟨n,u,eq⟩ := eq_unit_mul_pow_irreducible (neg_ne_zero.mpr (two_ne_zero : (2:R) ≠ 0)) hπ
  have val := congrArg ENat.toNat (addVal_def _ u hπ n eq)
  rw [← neg_one_mul,addVal_mul,addVal_eq_zero_iff.mpr isUnit_one.neg,
    zero_add,ENat.toNat_natCast] at val
  obtain ⟨m,rfl⟩ := (show Even n from val ▸ e)
  obtain ⟨a,b,h⟩ := norm_unit u
  intro anis
  apply one_ne_zero (α := R)
  refine (anis (π^m*a) (π^m*b) 1 0 ?_).2.2.1
  rw [binary_scale,h,pow_two,← pow_add,mul_comm,← eq]
  simp [binary]

include card in
theorem integral_criterion :
    Anisotropic R ↔ Odd (f * (addVal R 2).toNat) := by
  rw [Nat.odd_mul]
  refine ⟨fun h => ⟨?_,?_⟩,fun ⟨a,b⟩ => odd_degree card a b⟩
  · by_contra e
    exact even_residue card (Nat.not_odd_iff_even.mp e) h
  · by_contra e
    exact even_ramification (Nat.not_odd_iff_even.mp e) h

end
end ACSP.LocalHamilton
