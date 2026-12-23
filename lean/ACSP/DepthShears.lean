import ACSP.DepthPhase

/-! # Principal invariance bounds support before and after Fourier exchange -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}

theorem upper_single (j : I) {b : P} (hb : b ∈ O) :
    Principal O t (upper (single j j (t*b)) (transpose_single _ _ _)) := by
  rintro (l|l) (r|r)
  · exact ⟨0,O.zero_mem,by simp [upper,one_apply]⟩
  · by_cases a : j = l ∧ j = r
    · obtain ⟨rfl,rfl⟩ := a
      exact ⟨b,hb,by simp [upper,one_apply]⟩
    exact ⟨0,O.zero_mem,by simp [upper,one_apply,a]⟩
  · exact ⟨0,O.zero_mem,by simp [upper,one_apply]⟩
  · exact ⟨0,O.zero_mem,by simp [upper,one_apply]⟩

theorem lower_single (j : I) {b : P} (hb : b ∈ O) :
    Principal O t (lower (single j j (t*b)) (transpose_single _ _ _)) := by
  rintro (l|l) (r|r)
  · exact ⟨0,O.zero_mem,by simp [lower,one_apply]⟩
  · exact ⟨0,O.zero_mem,by simp [lower,one_apply]⟩
  · by_cases a : j = l ∧ j = r
    · obtain ⟨rfl,rfl⟩ := a
      exact ⟨b,hb,by simp [lower,one_apply]⟩
    exact ⟨0,O.zero_mem,by simp [lower,one_apply,a]⟩
  · exact ⟨0,O.zero_mem,by simp [lower,one_apply]⟩

variable [CharZero P] [ProperSpace P] {k : Type} [Field k] [CharP k 2]
    {ψ : P → kˣ} (A : Base O ψ) (i : I)
local notation "W" => Test k I P
local notation "ω" => A.action i c

def UpperFixed (c : Pˣ) (t : P) (f : W) : Prop :=
  ∀ (j : I) (b : P), b ∈ O →
    A.action i c (upper (single j j (t*b)) (transpose_single _ _ _)) f = f

def Fixed (c : Pˣ) (t : P) (f : W) : Prop :=
  ∀ g, Principal O t g → A.action i c g f = f

variable {f : Test k I P}

theorem support (h : Bounds O c s t) (fix : UpperFixed A i c t f)
    (x : I → P) (nx : f.val x ≠ 0) : Large O s x := by
  intro j
  apply (h.test _).mp
  apply A.detect
  intro b hb
  have e := congrArg (fun y : W => y.val x) (fix j b hb)
  have eq := (A.shear i c _ (transpose_single j j (t*b)) f x).symm.trans e
  rw [single_mulVec] at eq
  change (ψ (c.val * (x ⬝ᵥ Pi.single j (t*b*x j))) : k) * f.val x = _ at eq
  rw [dotProduct_single] at eq
  apply Units.ext
  rw [Units.val_one]
  apply mul_right_cancel₀ nx
  rw [one_mul,show c.val*t*(x j)^2*b = c.val*(x j*(t*b*x j)) by ring]
  exact eq

theorem fixed_support (h : Bounds O c s t) (fix : Fixed A i c t f)
    (x : I → P) (nx : f.val x ≠ 0) : Large O s x :=
  support A i h (fun j _ hb => fix _ (upper_single j hb)) x nx

end
end ACSP.Sp.Parameter.Depth
