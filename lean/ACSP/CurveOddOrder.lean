import ACSP.CurveDoubling
import Mathlib.FieldTheory.Finite.Basic


/-! # All points over the algebraic closure of the prime field have odd order -/
namespace ACSP.Inversion.HamiltonCurve

open scoped Classical
noncomputable section
variable {k J : Type} [Field k] [CharP k 2] [Fintype J] [DecidableEq J]


open WeierstrassCurve IntermediateField
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

omit [CharP k 2] in
theorem fourth_period (x : k) : ∃ n : ℕ, 0 < n ∧ x^(4^n) = x := by
  let L := (ZMod 2)⟮x⟯
  have : FiniteDimensional (ZMod 2) L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite L := Module.finite_of_finite (ZMod 2)
  let _ := Fintype.ofFinite L
  let y : L := ⟨x,mem_adjoin_simple_self _ _⟩
  let n := Module.finrank (ZMod 2) L
  have card : Fintype.card L = 2^n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  refine ⟨n,Module.finrank_pos,?_⟩
  have e : y^(4^n) = y := by
    rw [show (4:ℕ) = 2^2 from rfl,← pow_mul,mul_comm,pow_mul,← card]
    exact FiniteField.pow_card_pow 2 y
  exact congrArg Subtype.val e

omit [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] in
theorem one_fiber {x y z : k} (h : (E k).toAffine.Nonsingular x y)
    (hz : (E k).toAffine.Nonsingular x z) :
    Affine.Point.some x z hz = Affine.Point.some x y h ∨
    Affine.Point.some x z hz = -Affine.Point.some x y h := by
  have a := (equation x y).mp h.1
  have b := (equation x z).mp hz.1
  have c : (z-y)*(z+y+1) = 0 := by grind
  rcases mul_eq_zero.mp c with e | e
  · left
    rw [Affine.Point.some.injEq]
    exact ⟨rfl,sub_eq_zero.mp e⟩
  · right
    rw [Affine.Point.neg_some,Affine.Point.some.injEq,Shift.negative]
    exact ⟨rfl,by grind⟩

theorem point_odd (P : Points k) : ∃ n : ℕ, Odd n ∧ n • P = 0 := by
  cases P with
  | zero => exact ⟨1,odd_one,smul_zero _⟩
  | some x y h =>
    obtain ⟨n,pos,e⟩ := fourth_period x
    have d := double_pow x y h n
    rw [e] at d
    obtain ⟨z,hz,eq⟩ := d
    let P := Affine.Point.some x y h
    have fix : (2^(n+n):ℕ) • P = P := by
      rw [pow_add,mul_smul]
      rcases one_fiber h hz with a|a
      · have b : (2^n:ℕ) • P = P := eq.trans a
        rw [b,b]
      · have b : (2^n:ℕ) • P = -P := eq.trans a
        rw [b,smul_neg,b,neg_neg]
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show n+n ≠ 0 by omega)
    rw [hr,pow_succ'] at fix
    have p : 0 < 2^r := by positivity
    refine ⟨2*(2^r-1)+1,⟨_,rfl⟩,?_⟩
    have c : 2*2^r = 2*(2^r-1)+1+1 := by omega
    rw [c,add_smul,one_smul] at fix
    exact add_right_cancel (fix.trans (zero_add P).symm)


omit [DecidableEq J] in
theorem power_odd (x : J → Points k) : ∃ n : ℕ, Odd n ∧ n • x = 0 := by
  choose m odd kill using fun i => point_odd (x i)
  refine ⟨∏ i, m i,?_,?_⟩
  · apply Finset.prod_induction m Odd (fun _ _ => Odd.mul) odd_one
    exact fun i _ => odd i
  · funext i
    obtain ⟨z,hz⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [hz,Pi.smul_apply,mul_comm,mul_smul,kill,smul_zero,Pi.zero_apply]

end
end ACSP.Inversion.HamiltonCurve

