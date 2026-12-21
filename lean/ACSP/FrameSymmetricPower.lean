import ACSP.FrameSeesaw

/-! # The symmetric pullback formula on the first factor -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] {R : LocalFunctions k X}
    {F G H : Frame k X}

namespace ProductLaw
variable (L : ProductLaw R)

theorem recurrence (law : L.prod.Same (sumDiff F) (externalSquare F)) (n : ℕ) :
    R.Same (multiple F (n+2) * multiple F n) ((multiple F (n+1) * F)^2) := by
  let u : X → X × X := fun x => ((n+1 : ℕ) • x,x)
  have reg : R.RegularMap L.prod u := L.pair (L.regular_nsmul _) (regular_id R)
  have e : pullFrame (sumDiff F) u = multiple F (n+2) * multiple F n := by
    ext x y
    simp [u,pullFrame,sumDiff,tensorPair,multiple,add_smul,two_smul,one_smul,add_assoc]
  rw [← e]
  exact law.pull reg

theorem power_step {n : ℕ} (law : L.prod.Same (sumDiff F) (externalSquare F))
    (a : R.Same (multiple F n) (F^(n^2)))
    (b : R.Same (multiple F (n+1)) (F^((n+1)^2))) :
    R.Same (multiple F (n+2)) (F^((n+2)^2)) := by
  have r := (R.same_mul (same_self R (multiple F (n+2))) a.reverse).chain
    ((L.recurrence law n).chain ((R.same_mul b (same_self R F)).powers 2))
  rw [← pow_succ,← pow_mul,show ((n+1)^2+1)*2 = (n+2)^2 + n^2 by ring,pow_add F ((n+2)^2)] at r
  exact r.cancel_right

theorem power_formula (law : L.prod.Same (sumDiff F) (externalSquare F)) (n : ℕ) :
    R.Same (multiple F n) (F^(n^2)) := by
  suffices R.Same (multiple F n) (F^(n^2)) ∧
      R.Same (multiple F (n+1)) (F^((n+1)^2)) from this.1
  induction n with
  | zero =>
    constructor
    · rw [show multiple F 0 = pullFrame F (fun _ : X => 0) by ext; simp [multiple,pullFrame]]
      simpa using pull_const R F 0
    · rw [show multiple F (0+1) = F by ext; simp [multiple]]
      simpa using same_self R F
  | succ n ih => exact ⟨ih.2,L.power_step law ih.1 ih.2⟩

end ProductLaw

namespace Root
variable {P B : Type} [AddCommGroup P] [AddCommGroup B] {φ : X →+ B}
    (D : Root k P φ) (L : ProductLaw D.functions)

/-- The square theorem for opposite translates of the fourth power. -/
theorem opposite_fourth (x : X) :
    D.functions.Same (move D.M x * move D.M (-x)) (D.M * D.M) := by
  have a := (D.opposite x).powers 4
  rw [mul_pow] at a
  have m : D.M = D.N^4 := by unfold M Root.L; rw [show 4 = 2*2 by decide,pow_mul,pow_two,pow_two]
  rw [m,move_pow,move_pow]
  have b : D.L^4 = D.N^4 * D.N^4 := mul_pow _ _ _
  rwa [b] at a

theorem symmetric_multiple (ss : L.Seesaw D.M)
    (symm : D.functions.Same (pullFrame D.M Neg.neg) D.M) (n : ℕ) :
    D.functions.Same (multiple D.M n) (D.M^(n^2)) :=
  L.power_formula (L.addition ss symm D.opposite_fourth) n

end Root
end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
