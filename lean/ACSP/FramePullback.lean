import ACSP.FrameMultiplication

/-! # Pulling back a change of local frames along a regular map -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] {R : LocalFunctions k X}
    {F G H : Frame k X}

variable {Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    {S : LocalFunctions k Y} {T : LocalFunctions k Z}

def RegularMap (R : LocalFunctions k X) (S : LocalFunctions k Y) (u : X → Y) : Prop :=
  ∀ x f, f ∈ S.ring (u x) → (fun y => f (u y)) ∈ R.ring x

theorem RegularMap.comp {u : X → Y} {v : Y → Z}
    (hv : S.RegularMap T v) (hu : R.RegularMap S u) :
    R.RegularMap T (v ∘ u) :=
  fun x f h => hu x _ (hv (u x) f h)

theorem regular_id (R : LocalFunctions k X) : R.RegularMap R id :=
  fun _ _ h => h

theorem regular_const (R : LocalFunctions k X) (S : LocalFunctions k Y) (a : Y) :
    R.RegularMap S (fun _ => a) :=
  fun x f _ => (R.ring x).algebraMap_mem (f a)

def pullFrame (F : Frame k Y) (u : X → Y) : Frame k X :=
  fun x y => F (u x) (u y)

theorem Same.pull {A B : Frame k Y} (h : S.Same A B)
    {u : X → Y} (hu : R.RegularMap S u) :
    R.Same (pullFrame A u) (pullFrame B u) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨fun x => c (u x),fun x => hu x _ (hc (u x))⟩

omit [AddCommGroup Y] in
theorem pull_const (R : LocalFunctions k X) (A : Frame k Y) (a : Y) :
    R.Same (pullFrame A (fun _ => a)) 1 := by
  refine ⟨fun _ => A a a,fun x => ?_⟩
  simp only [pullFrame,Pi.one_apply,one_mul,div_self',Units.val_one]
  exact (R.ring x).one_mem

theorem Same.cancel_right (h : R.Same (F*H) (G*H)) : R.Same F G := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun x => ?_⟩
  simpa only [Pi.mul_apply,mul_right_comm (G x _) (H x _),mul_div_mul_right_eq_div] using hc x

theorem Same.powers (h : R.Same F G) (n : ℕ) : R.Same (F^n) (G^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact same_self _ _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact R.same_mul ih h

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
