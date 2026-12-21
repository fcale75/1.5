import ACSP.CurvePrimaryPart

/-! # Pairing a point with a compatible family of division points -/
namespace ACSP.Arithmetic.HamiltonSplit.PrimeTate
open Inversion HamiltonCurve Pole
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {w : Omega k}
    {p : ℕ} [Fact p.Prime] (T : PrimeTate w p)

variable {G : Type} [AddCommGroup G]

structure DivisionTest (G k : Type) [AddCommGroup G] [Field k] [CharP k 2] (p : ℕ) where
  point : ℕ → G →+ Points k
  killed : ∀ n x, p^n • point n x = 0
  step : ∀ n x, p • point (n+1) x = point n x

namespace DivisionTest
variable (U : DivisionTest G k p) (odd : Odd p)
local notation "L" => CurveSections.level (polynomialSections k p odd)

def value (x : Points k) (y : G) : Additive kˣ :=
  let z := T.primary x
  let n := (T.range_killed z).choose
  (L n).pair z.val (U.point n y)

theorem raise {n m : ℕ} {x : Points k} (hx : p^n • x = 0) (le : n ≤ m) (y : G) :
    p^m • x = 0 ∧ (L n).pair x (U.point n y) = (L m).pair x (U.point m y) := by
  induction m,le using Nat.le_induction with
  | base => exact ⟨hx,rfl⟩
  | succ m _ ih =>
    refine ⟨CurveSections.up ih.1,ih.2.trans ?_⟩
    rw [← U.step m y]
    exact (polynomialSections k p odd).step odd ih.1 (U.killed _ _)

theorem eval {n : ℕ} {x : Points k} (hx : p^n • (T.primary x).val = 0) (y : G) :
    DivisionTest.value T U odd x y = (L n).pair (T.primary x).val (U.point n y) := by
  let m := (T.range_killed (T.primary x)).choose
  exact (U.raise odd (T.range_killed (T.primary x)).choose_spec (le_max_left m n) y).2.trans
    (U.raise odd hx (le_max_right m n) y).2.symm

def character : Points k →+ (G →+ Additive kˣ) where
  toFun x := {
    toFun := DivisionTest.value T U odd x
    map_zero' := by
      obtain ⟨n,h⟩ := T.range_killed (T.primary x)
      have e := (L n).add_right h (U.killed n 0) (U.killed n 0)
      rw [map_zero,add_zero] at e
      rw [DivisionTest.eval T U odd h,map_zero]
      exact add_left_cancel (e.symm.trans (add_zero _).symm)
    map_add' y z := by
      obtain ⟨n,h⟩ := T.range_killed (T.primary x)
      rw [DivisionTest.eval T U odd h,DivisionTest.eval T U odd h,DivisionTest.eval T U odd h,map_add]
      exact (L n).add_right h (U.killed _ _) (U.killed _ _) }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    change DivisionTest.value T U odd 0 y = 0
    have e : p^0 • (T.primary 0).val = 0 := by rw [map_zero]; exact smul_zero _
    have a := U.killed 0 y
    rw [pow_zero,one_smul] at a
    rw [DivisionTest.eval T U odd e,a,map_zero]
    exact (L 0).alt (smul_zero _)
  map_add' x z := by
    apply AddMonoidHom.ext
    intro y
    change DivisionTest.value T U odd (x+z) y = DivisionTest.value T U odd x y + DivisionTest.value T U odd z y
    obtain ⟨n,h⟩ := T.range_killed (T.primary x)
    obtain ⟨m,g⟩ := T.range_killed (T.primary z)
    have hx := (U.raise odd h (le_max_left n m) y).1
    have hz := (U.raise odd g (le_max_right n m) y).1
    have t : p^(max n m) • (T.primary (x+z)).val = 0 := by
      rw [map_add,AddSubgroup.coe_add,smul_add,hx,hz,add_zero]
    rw [DivisionTest.eval T U odd t,DivisionTest.eval T U odd hx,DivisionTest.eval T U odd hz,map_add,AddSubgroup.coe_add]
    exact (L _).add_left hx hz (U.killed _ _)

end DivisionTest

end
end ACSP.Arithmetic.HamiltonSplit.PrimeTate
