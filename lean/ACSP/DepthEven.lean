import ACSP.DepthOppositePairs

/-! # Fixed vectors in the even constituent -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
variable [CharZero P] [ProperSpace P] {k : Type} [Field k] [CharP k 2]
    {ψ : P → kˣ} (A : Base O ψ) (i : I)
local notation "W" => Test k I P
local notation "ω" => A.action i c
variable {Y : Type} [AddCommGroup Y] (R : Reps I O c s Y)

include A R in
omit [Fintype I] [DecidableEq I] [ProperSpace P] [CharP k 2] in
theorem Reps.free (y : Y) (eq : y = -y) : y = 0 := by
  have a := R.neg y
  rw [← eq] at a
  have z := small_half A (small_sub (small_zero (O := O) (c := c) (s := s)) a)
  have e : (2:P)⁻¹ • (0 - (-R.pt y - R.pt y)) = R.pt y := by
    funext j
    simp only [Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply,smul_eq_mul]
    ring
  rw [e] at z
  exact R.unique _ _ (small_sub z R.zero)

variable (h : Bounds O c s t) {f : Test k I P} (fix : Fixed A i c t f)
include h fix

theorem Reps.origin : f.val (R.pt 0) = f.val 0 :=
  same_value A i h fix (by rw [sub_zero]; exact R.zero)

theorem Reps.reflect (y : Y) : f.val (-R.pt y) = f.val (R.pt (-y)) :=
  same_value A i h fix (R.neg y)

theorem Reps.even (eq : ∀ y, f.val (R.pt (-y)) = f.val (R.pt y)) :
    ∀ x, f.val (-x) = f.val x := by
  intro x
  by_cases b : Large O s x
  · obtain ⟨y,a⟩ := R.cover x b
    have n : Small O c s (-x - -R.pt y) := by
      rw [neg_sub_neg]
      simpa only [zero_sub,neg_sub] using small_sub small_zero a
    rw [same_value A i h fix n,R.reflect A i h fix,eq,same_value A i h fix a]
  have neg : ¬ Large O s (-x) := by simpa only [Large,Pi.neg_apply,neg_div,neg_mem_iff] using b
  exact (not_ne_iff.mp (mt (fixed_support A i h fix _) neg)).trans
    (not_ne_iff.mp (mt (fixed_support A i h fix _) b)).symm

end
end ACSP.Sp.Parameter.Depth
