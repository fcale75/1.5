import ACSP.FourthPowerSections

/-! # Sections in local frames on the geometric points of a variety

Choose a basis in each fiber, without asking the bases to vary regularly.
A frame F at x converts these coordinates to a regular trivialization
near x. Its values away from that neighbourhood are immaterial. -/
namespace ACSP.Arithmetic.HamiltonSplit
noncomputable section

structure LocalFunctions (k X : Type) [Field k] [AddCommGroup X] where
  [top : TopologicalSpace X]
  [irr : PreirreducibleSpace X]
  plus : ∀ x : X, Continuous (fun a => x + a)
  minus : ∀ x : X, Continuous (fun a => x - a)
  ring : X → Subalgebra k (X → k)
  translate : ∀ x a f, f ∈ ring (x+a) → (fun y => f (y+a)) ∈ ring x
  cancel : ∀ x f g, f ∈ ring x → f x ≠ 0 → f * g ∈ ring x → g ∈ ring x
  nonzero : ∀ x f, f ∈ ring x → f x ≠ 0 → {y | f y ≠ 0} ∈ @nhds X top x

namespace LocalFunctions
variable {k X : Type} [Field k] [AddCommGroup X] (R : LocalFunctions k X)
abbrev Frame (k X : Type) [Field k] := X → X → kˣ

def move (F : Frame k X) (a : X) : Frame k X := fun x y => F (x+a) (y+a)

@[simp] theorem move_zero (F : Frame k X) : move F 0 = F := by
  ext x y
  simp [move]

theorem move_mul (F G : Frame k X) (a : X) :
    move (F*G) a = move F a * move G a := rfl

def sections (F : Frame k X) : Submodule k (X → k) where
  carrier := {s | ∀ x, (fun y => (F x y).val * s y) ∈ R.ring x}
  zero_mem' x := by
    simp only [Pi.zero_apply,mul_zero]
    exact (R.ring x).zero_mem
  add_mem' {s t} hs ht x := by
    convert (R.ring x).add_mem (hs x) (ht x) using 1
    ext y
    simp [mul_add]
  smul_mem' c s hs x := by
    have h : (c • (fun y => (F x y).val * s y)) ∈ R.ring x :=
      (R.ring x).toSubmodule.smul_mem c (hs x)
    convert h using 1
    ext y
    simp [mul_left_comm]

def value (F : Frame k X) (x : X) : R.sections F →ₗ[k] k :=
  (LinearMap.proj x).comp (R.sections F).subtype

theorem open_nonzero {F : Frame k X} (s : R.sections F) :
    @IsOpen X R.top {x | s.val x ≠ 0} := by
  let _ := R.top
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  apply Filter.mem_of_superset (R.nonzero x _ (s.property x) (mul_ne_zero (F x x).ne_zero hx))
  exact fun y hy => (mul_ne_zero_iff.mp hy).2

def shift {F : Frame k X} (s : R.sections F) (a : X) : R.sections (move F a) :=
  ⟨fun x => s.val (x+a),fun x => R.translate x a _ (s.property (x+a))⟩

def tensor {F G : Frame k X} (s : R.sections F) (t : R.sections G) :
    R.sections (F * G) :=
  ⟨s.val * t.val,by
    intro x
    convert (R.ring x).mul_mem (s.property x) (t.property x) using 1
    ext y
    simp only [Pi.mul_apply, Units.val_mul]
    ring⟩

/-- Multiplication by c in the chosen fiber bases is a change of
line bundle from F to G. The quotient test is symmetric because
a regular function with nonzero value has a regular inverse. -/
def Same (F G : Frame k X) : Prop :=
  ∃ c : X → kˣ, ∀ x, (fun y => ((G x y * c y / F x y) : kˣ).val) ∈ R.ring x

theorem same_mul {F G H I : Frame k X} (a : R.Same F G) (b : R.Same H I) :
    R.Same (F*H) (G*I) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  refine ⟨c*d,fun x => ?_⟩
  convert (R.ring x).mul_mem (hc x) (hd x) using 1
  ext y
  simp only [Pi.mul_apply, ← Units.val_mul]
  congr 1
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem transport {F G : Frame k X} (h : R.Same F G) (s : R.sections F) :
    ∃ t : R.sections G, ∀ x, t.val x = 0 ↔ s.val x = 0 := by
  obtain ⟨c,hc⟩ := h
  have reg : (fun y => (c y).val * s.val y) ∈ R.sections G := by
    intro x
    convert (R.ring x).mul_mem (hc x) (s.property x) using 1
    ext y
    change (G x y).val * ((c y).val * s.val y) =
      (G x y * c y / F x y).val * ((F x y).val * s.val y)
    simp only [← mul_assoc,← Units.val_mul,div_mul_cancel]
  exact ⟨⟨_,reg⟩,fun x => (mul_eq_zero.trans (or_iff_right (c x).ne_zero))⟩

end LocalFunctions
end
end ACSP.Arithmetic.HamiltonSplit
