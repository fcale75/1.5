import ACSP.DepthEven

/-! # Coordinates for the fixed part of the even functions vanishing at zero -/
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

def vectors (c : Pˣ) (t : P) : Submodule k (Test k I P) where
  carrier := {f | Fixed A i c t f ∧ (∀ x, f.val (-x) = f.val x) ∧ f.val 0 = 0}
  zero_mem' := ⟨fun _ _ => map_zero _,fun _ => rfl,rfl⟩
  add_mem' := by
    rintro f z ⟨a,b,d⟩ ⟨a',b',d'⟩
    exact ⟨fun g h => by rw [map_add,a g h,a' g h],fun x => by simp [b,b'],by simp [d,d']⟩
  smul_mem' := by
    rintro r f ⟨a,b,d⟩
    exact ⟨fun g h => by rw [map_smul,a g h],fun x => by simp [b],by simp [d]⟩

variable (e : Y ↪ ℕ)

def samples (R : Reps I O c s Y) (e : Y ↪ ℕ) (t : P) : vectors A i c t →ₗ[k] (Half e → k) where
  toFun f y := f.val.val (R.pt y.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (h : Bounds O c s t)
include h

theorem injective_samples : Function.Injective (samples A i R e t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f z
  obtain ⟨fix,even,zero⟩ := f.property
  have van (y : Half e) : f.val.val (R.pt y.val) = 0 := congrFun z y
  apply Subtype.ext
  apply determined A i R h fix (z := 0) (fun _ _ => map_zero _)
  intro y
  change f.val.val (R.pt y) = 0
  by_cases b : y = 0
  · rw [b,R.origin A i h fix,zero]
  obtain ⟨⟨u,d⟩,p⟩ := (signs_bijective e (R.free A)).2 ⟨y,b⟩
  have eq := congrArg Subtype.val p
  cases d
  · change -u.val = y at eq
    rw [← eq,← R.reflect A i h fix,even,van]
  exact (show u.val = y from eq) ▸ van u

variable [Fintype Y]

theorem surjective_samples : Function.Surjective (samples A i R e t) := by
  intro u
  obtain ⟨f,fix,val⟩ := interpolate A i R h (extend e u)
  have even := R.even A i h fix (fun y => by rw [val,val,extend_even])
  have zero : f.val 0 = 0 := by rw [← R.origin A i h fix,val,extend_zero]
  exact ⟨⟨f,fix,even,zero⟩,funext fun y => (val y.val).trans (extend_value e u y)⟩

end
end ACSP.Sp.Parameter.Depth
