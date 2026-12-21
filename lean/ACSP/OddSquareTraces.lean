import ACSP.OddMatrixReduction

/-! # Lifting traces by squaring around an odd cycle

For two sequences with the same odd period and the same recurrence
x(2i) = x(i)² - c(i), congruence modulo the maximal ideal implies
equality. The largest difference cannot have a predecessor. -/
namespace ACSP.Hecke.Wild
open OddDivision
noncomputable section
local notation "K" => PadicAlgCl 2
variable {k : Type} [Field k] [CharP k 2] {π : order (PadicAlgCl 2) →+* k}

theorem Reduces.small_sum {x y : K} {a : k} (hx : Reduces π x a) (hy : Reduces π y a) :
    ‖x+y‖ < 1 := by
  have neg : Reduces π (-y) a := by
    obtain ⟨b,rfl,rfl⟩ := hy
    exact ⟨-b,rfl,by rw [map_neg,CharTwo.neg_eq]⟩
  simpa only [sub_neg_eq_add] using hx.near neg

theorem odd_cycle {m : ℕ} (hm : Odd m) {x y : ℕ → K}
    (px : Function.Periodic x m) (py : Function.Periodic y m)
    (same : ∀ i, ∃ a, Reduces π (x i) a ∧ Reduces π (y i) a)
    (step : ∀ i, x (2*i) - y (2*i) = x i ^ 2 - y i ^ 2) :
    ∀ i, x i = y i := by
  let d := fun i => ‖x i - y i‖
  have per : Function.Periodic d m := by intro i; simp only [d,px i,py i]
  obtain ⟨j,_,best⟩ := Finset.exists_max_image (Finset.range m) d
    ⟨0,Finset.mem_range.mpr hm.pos⟩
  have bound (i : ℕ) : d i ≤ d j := by
    have h := per.nat_mul (i / m) (i % m)
    rw [Nat.cast_id,Nat.mul_comm (i / m),Nat.mod_add_div] at h
    rw [h]
    exact best _ (Finset.mem_range.mpr (Nat.mod_lt i hm.pos))
  have zero : d j ≤ 0 := by
    by_contra! pos
    obtain ⟨l,hl⟩ := hm
    let r := j * (l+1)
    have pred : d (2*r) = d j := by
      rw [show 2*r = j + j*m by dsimp [r]; rw [hl]; ring]
      exact per.nat_mul j j
    obtain ⟨a,hx,hy⟩ := same r
    have lt : d (2*r) < d j := by
      change ‖x (2*r) - y (2*r)‖ < _
      rw [step,sq_sub_sq,norm_mul]
      exact (mul_le_mul_of_nonneg_left (bound r) (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left pos (hx.small_sum hy))
    exact lt.ne pred
  intro i
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((bound i).trans zero))

end
end ACSP.Hecke.Wild
