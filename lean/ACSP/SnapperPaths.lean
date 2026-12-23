import ACSP.SnapperDirections

/-! # Newton interpolation with a variable base point -/
namespace ACSP.Polarization.Snapper
noncomputable section
variable {B : Type} [AddCommGroup B]
set_option maxHeartbeats 1600000

open Polynomial

def locallyPolynomial (f : B → ℤ) : Prop := ∀ x : B, ∃ r : ℕ, (delta x)^[r] f = 0

def path (u : ℕ → B) : Prop := ∀ f : B → ℤ, locallyPolynomial f →
    ∃ p : Polynomial ℝ, ∀ n : ℕ, p.eval (n:ℝ) = (f (u n) : ℝ)

theorem constant_path (b : B) : path (fun _ => b) := by
  intro f _
  exact ⟨C (f b : ℝ), fun _ => eval_C⟩

theorem locallyPolynomial.iterate {f : B → ℤ} (h : locallyPolynomial f) (a : B) (j : ℕ) :
    locallyPolynomial ((delta a)^[j] f) := by
  intro b
  obtain ⟨r,e⟩ := h b
  exact ⟨r,by rw [((delta_comm b a).iterate_iterate r j),e,delta_zero]⟩

theorem expansion {f : B → ℤ} (a : B) {r : ℕ} (e : (delta a)^[r] f = 0) (b : B) (n : ℕ) :
    f (n • a + b) = ∑ j ∈ Finset.range r, (n.choose j : ℤ) * (delta a)^[j] f b := by
  have t := shift_eq_sum_fwdDiff_iter (1:ℕ) (fun m : ℕ => f (m • a + b)) n 0
  simp only [smul_eq_mul,mul_one,zero_add,nsmul_eq_mul (α := ℤ),delta_along,zero_smul] at t
  refine t.trans ?_
  apply Finset.sum_congr_of_eq_on_inter
  · intro j _ hr
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt (mt Finset.mem_range.mpr hr))
    rw [add_comm r d,Function.iterate_add_apply,e,delta_zero]
    simp
  · intro j _ hn
    have lt : n < j := Nat.lt_of_succ_le (le_of_not_gt (mt Finset.mem_range.mpr hn))
    simp [Nat.choose_eq_zero_of_lt lt]
  · intros; rfl

theorem path.shift {u : ℕ → B} (h : path u) (a : B)
    (t : ℕ → ℕ) (q : Polynomial ℝ) (hq : ∀ n : ℕ, q.eval (n:ℝ) = (t n:ℝ)) :
    path (fun n => t n • a + u n) := by
  intro f hf
  obtain ⟨r,e⟩ := hf a
  choose g hg using fun j : ℕ => h _ (hf.iterate a j)
  choose p hp using choose_polynomial
  refine ⟨∑ j ∈ Finset.range r, (p j).comp q * g j,fun n => ?_⟩
  rw [expansion a e _ (t n)]
  simp [eval_finsetSum,eval_comp,hq,hp,hg]

end
end ACSP.Polarization.Snapper
