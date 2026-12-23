import ACSP.DepthIndicator

/-! # Congruent Schrödinger operators on an indicator -/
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
variable {f : Test k I P}

omit [CharZero P] [ProperSpace P] [CharP k 2] [DecidableEq I] in
theorem delta_shift (hf : Delta O c s f) {u v y : I → P}
    (e : Small O c s (v-y))
    (q : ∀ x, Small O c s (x-y) → ψ (2*c.val*(u ⬝ᵥ (x - (2:P)⁻¹ • v))) = 1) :
    Shift A c u v f = Shift A c 0 y f := by
  apply Subtype.ext
  funext x
  rw [shift_eval,translation,← hf.constant (x := x-y) (y := x-v) (by
    rw [sub_sub_sub_cancel_left]; exact e)]
  by_cases b : Small O c s (x-y)
  · rw [q x b,Units.val_one,one_mul]
  rw [hf.2 _ b,mul_zero]

include A in
omit [Fintype I] [CharZero P] [ProperSpace P] [CharP k 2] [DecidableEq I] in
theorem small_half {v : I → P} (a : Small O c s v) :
    Small O c s ((2:P)⁻¹ • v) := by
  intro j
  rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
  exact O.mul_mem A.half (a j)

omit [CharZero P] [ProperSpace P] [CharP k 2] [DecidableEq I] in
theorem delta_mixed (hf : Delta O c s f) {u v : I → P}
    (a : Large O s u) (b : Small O c s v) : Shift A c u v f = f := by
  have eq := delta_shift A hf (u := u) (v := v) (y := 0) (by rw [sub_zero]; exact b)
    (fun x hx => phase A a (small_sub (by rwa [sub_zero] at hx) (small_half A b)))
  rw [eq]
  exact Subtype.ext (funext fun x => (translation A 0 f x).trans (by rw [sub_zero]))

variable (h : Bounds O c s t)
include h

omit [CharZero P] [ProperSpace P] [CharP k 2] [DecidableEq I] in
theorem delta_translated (hf : Delta O c s f) {u v y : I → P}
    (a : Small O c s u) (b : Small O c s (v-y)) (big : Large O s y) :
    Shift A c u v f = Shift A c 0 y f := by
  apply delta_shift A hf b
  intro x hx
  have lx : Large O s x := by simpa only [sub_add_cancel] using large_add (h.le hx) big
  have lv : Large O s v := by simpa only [sub_add_cancel] using large_add (h.le b) big
  rw [dotProduct_comm]
  refine phase A ?_ a
  intro j
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_div,mul_div_assoc]
  exact O.sub_mem (lx j) (O.mul_mem A.half (lv j))

end
end ACSP.Sp.Parameter.Depth
