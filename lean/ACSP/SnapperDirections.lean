import ACSP.SnapperNewton

/-! # Finite differences in a difference of two directions -/
namespace ACSP.Polarization.Snapper
noncomputable section
variable {B : Type} [AddCommGroup B]

def delta (x : B) (f : B → ℤ) (t : B) : ℤ := f (x+t) - f t

theorem delta_comm (x y : B) : Function.Commute (delta x) (delta y) := by
  intro f
  funext t
  unfold delta
  rw [add_left_comm y x]
  abel

theorem delta_zero (x : B) (i : ℕ) : (delta x)^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    funext t
    simp [delta]

theorem delta_sub_shift (x y : B) (f g : B → ℤ) (i : ℕ) :
    (delta x)^[i] (fun t => f (t-y) - g (t-y)) =
      fun t => (delta x)^[i] f (t-y) - (delta x)^[i] g (t-y) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ i f,
      Function.iterate_succ_apply' _ i g,ih]
    funext t
    simp only [delta,add_sub_assoc]
    abel

theorem delta_sub (x y : B) (f : B → ℤ) (r s : ℕ)
    (hx : (delta x)^[r] f = 0) (hy : (delta y)^[s] f = 0) :
    (delta (x-y))^[r+s] f = 0 := by
  induction r generalizing f s with
  | zero =>
    change f = 0 at hx
    rw [hx,delta_zero]
  | succ r ih =>
    induction s generalizing f with
    | zero =>
      change f = 0 at hy
      rw [hy,delta_zero]
    | succ s jh =>
      have a := ih (delta x f) (s+1) (by rw [← Function.iterate_succ_apply]; exact hx)
        (by rw [((delta_comm y x).iterate_left _),hy,← Function.iterate_one (delta x),delta_zero])
      have b := jh (delta y f)
        (by rw [((delta_comm x y).iterate_left _),hx,← Function.iterate_one (delta y),delta_zero])
        (by rw [← Function.iterate_succ_apply]; exact hy)
      have eq : delta (x-y) f = fun t => delta x f (t-y) - delta y f (t-y) := by
        funext t
        simp only [delta,show ∀ z : B, y + (z - y) = z by intro z; abel,
          show x - y + t = x + (t - y) by abel]
        abel
      rw [← add_assoc,Function.iterate_succ_apply,eq,delta_sub_shift,b,show r+1+s = r+(s+1) by omega,a]
      funext t
      simp

theorem delta_along (x t : B) (f : B → ℤ) (r n : ℕ) :
    (fwdDiff (1:ℕ))^[r] (fun m => f (m • x + t)) n =
      (delta x)^[r] f (n • x + t) := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (delta x)]
    simp only [fwdDiff,ih,delta,succ_nsmul,add_comm (n • x) x,add_assoc]

end
end ACSP.Polarization.Snapper
