import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.Abel

namespace ACSP.Polarization.Snapper
noncomputable section
variable (m : ℕ)

theorem diff_comm (j : ℕ) :
    Function.Commute (fwdDiff (G := ℤ) m) (fwdDiff j) := by
  intro f
  funext n
  simp only [fwdDiff]
  rw [add_right_comm n m j]
  abel

theorem one_step (f : ℕ → ℤ) :
    fwdDiff 1 f = fwdDiff (m+1) f + (fun n => -(fwdDiff m f (n+1))) := by
  funext n
  simp only [fwdDiff,Pi.add_apply]
  rw [add_comm m 1,← add_assoc]
  abel

theorem killed_later {f : ℕ → ℤ} {a : ℕ} (h : (fwdDiff m)^[a] f = 0)
    {b : ℕ} (le : a ≤ b) : (fwdDiff m)^[b] f = 0 := by
  induction b, le using Nat.le_induction with
  | base => exact h
  | succ b _ ih =>
    rw [Function.iterate_succ_apply',ih]
    funext n
    simp [fwdDiff]

theorem consecutive (f : ℕ → ℤ) (a b : ℕ)
    (h : (fwdDiff m)^[a] f = 0) (j : (fwdDiff (m+1))^[b] f = 0) :
    (fwdDiff 1)^[a+b] f = 0 := by
  induction a generalizing b f with
  | zero =>
    change f = 0 at h
    exact killed_later 1 (a := 0) h (Nat.zero_le _)
  | succ a ia =>
    induction b generalizing f with
    | zero =>
      change f = 0 at j
      exact killed_later 1 (a := 0) j (Nat.zero_le _)
    | succ b ib =>
      have lo := ia (fwdDiff m f) (b+1) (by rw [← Function.iterate_succ_apply]; exact h)
        (by rw [((diff_comm (m+1) m).iterate_left _), j]; funext n; simp [fwdDiff])
      have hi := ib (fwdDiff (m+1) f)
        (by rw [((diff_comm m (m+1)).iterate_left _),h]; funext n; simp [fwdDiff])
        (by rw [← Function.iterate_succ_apply]; exact j)
      rw [← add_assoc,Function.iterate_succ_apply,one_step m]
      rw [show a+1+b = a+(b+1) by omega] at hi ⊢
      rw [fwdDiff_iter_add,hi,zero_add]
      have neg : (fun n => -(fwdDiff m f (n+1))) = (-1:ℤ) • (fun n => fwdDiff m f (n+1)) := by
        funext n
        simp
      rw [neg,fwdDiff_iter_const_smul]
      funext n
      rw [Pi.smul_apply,fwdDiff_iter_comp_add,lo]
      simp

end
end ACSP.Polarization.Snapper
