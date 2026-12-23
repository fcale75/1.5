import ACSP.DepthPhase

/-! # The indicator of the period lattice is determined by its symmetries -/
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

def Delta (O : Subring P) (c s : Pˣ) (f : W) : Prop :=
  (∀ x, Small O c s x → f.val x = 1) ∧ (∀ x, ¬ Small O c s x → f.val x = 0)

include A in
omit [CharZero P] [CharP k 2] [DecidableEq I] in
theorem exists_delta (c s : Pˣ) : ∃ f : W, Delta O c s f := by
  let e : (I → P) ≃ₜ (I → P) := Homeomorph.smulOfNeZero (c.val*s.val)
    (mul_ne_zero c.ne_zero s.ne_zero)
  obtain ⟨φ,b⟩ := A.integral.exists_ball k I
  exact ⟨⟨φ.val ∘ e,φ.property.1.comp_continuous e.continuous,
    e.isCompact_preimage.mpr φ.property.2⟩,fun x hx => b.1 (e x) hx,fun x hx => b.2 (e x) hx⟩

variable {f : Test k I P}

omit [CharZero P] [CharP k 2] [DecidableEq I] [ProperSpace P] [Fintype I] in
theorem Delta.constant (hf : Delta O c s f) {x y : I → P} (h : Small O c s (x-y)) :
    f.val x = f.val y := by
  by_cases b : Small O c s y
  · have a := small_add h b
    rw [sub_add_cancel] at a
    rw [hf.1 x a,hf.1 y b]
  have a : ¬ Small O c s x := by
    intro a
    apply b
    simpa only [sub_sub_cancel] using small_sub a h
  rw [hf.2 x a,hf.2 y b]

omit [CharZero P] [CharP k 2] [DecidableEq I] [ProperSpace P] [Fintype I] in
theorem Delta.even (hf : Delta O c s f) (x : I → P) : f.val (-x) = f.val x := by
  have e : Small O c s (-x) ↔ Small O c s x := by simp [Small]
  by_cases b : Small O c s x
  · rw [hf.1 x b,hf.1 _ (e.mpr b)]
  rw [hf.2 x b,hf.2 _ (mt e.mp b)]

omit [CharP k 2] [ProperSpace P] in
theorem delta_of_fixed (one : f.val 0 = 1)
    (fix : ∀ u v : I → P, Large O s u → Small O c s v → Shift A c u v f = f) :
    Delta O c s f := by
  constructor
  · intro x hx
    have h := congrArg (fun y : W => y.val x)
      (fix 0 x (by simp [Large]) hx)
    simpa only [translation,sub_self,one] using h.symm
  intro x ne
  by_contra nx
  apply ne
  apply detected A
  intro u hu
  have h := congrArg (fun y : W => y.val x) (fix u 0 hu small_zero)
  change (Shift A c u 0 f).val x = f.val x at h
  rw [shift_eval,smul_zero,sub_zero] at h
  exact Units.ext (mul_right_cancel₀ nx (h.trans (one_mul _).symm))

end
end ACSP.Sp.Parameter.Depth
