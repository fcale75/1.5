import ACSP.ScaledWeil

/-! # The two lattices at an odd principal level

The support lattice is s O^m and its dual for the scaled character
is (c s)⁻¹ O^m. A matrix congruent to one modulo t carries every
point of the first lattice to itself modulo the second.
-/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}

structure Bounds (O : Subring P) (c s : Pˣ) (t : P) : Prop where
  test : ∀ x : P, c.val * t * x^2 ∈ O ↔ x / s.val ∈ O
  nested : (c.val * s.val ^ 2)⁻¹ ∈ O

def Principal (O : Subring P) (t : P) (g : GroupSp I P) : Prop :=
  ∀ a b, ∃ z ∈ O, (g.val - 1) a b = t*z

variable {J : Type}

def Large (O : Subring P) (s : Pˣ) (x : J → P) : Prop :=
  ∀ j, x j / s.val ∈ O

def Small (O : Subring P) (c s : Pˣ) (x : J → P) : Prop :=
  ∀ j, c.val * s.val * x j ∈ O

theorem small_zero : Small O c s (0 : J → P) := by simp [Small]

theorem small_add {x y : J → P} (a : Small O c s x) (b : Small O c s y) :
    Small O c s (x+y) := by
  intro j
  rw [Pi.add_apply,mul_add]
  exact O.add_mem (a j) (b j)

theorem small_sub {x y : J → P} (a : Small O c s x) (b : Small O c s y) :
    Small O c s (x-y) := by
  intro j
  rw [Pi.sub_apply,mul_sub]
  exact O.sub_mem (a j) (b j)

theorem large_add {x y : J → P} (a : Large O s x) (b : Large O s y) :
    Large O s (x+y) := by
  intro j
  rw [Pi.add_apply,add_div]
  exact O.add_mem (a j) (b j)

variable (h : Bounds O c s t)
include h

theorem Bounds.le {x : J → P} (a : Small O c s x) : Large O s x := by
  intro j
  rw [show x j / s.val = (c.val*s.val^2)⁻¹ * (c.val*s.val*x j) by field_simp]
  exact O.mul_mem h.nested (a j)

theorem Bounds.moves {g : GroupSp I P} (hg : Principal O t g)
    {m : Vec I P} (hm : Large O s m) : Small O c s (act g m - m) := by
  have hs := (h.test s.val).mpr (by rw [div_self s.ne_zero]; exact O.one_mem)
  have eq : act g m - m = (g.val - 1) *ᵥ m := by rw [sub_mulVec,one_mulVec]; rfl
  rw [eq]
  intro a
  rw [mulVec,dotProduct,Finset.mul_sum]
  apply O.sum_mem
  intro b _
  obtain ⟨z,hz,e⟩ := hg a b
  rw [e,show c.val*s.val*(t*z*m b) = c.val*t*s.val^2*z*(m b / s.val) by field_simp]
  exact O.mul_mem (O.mul_mem hs hz) (hm b)

end
end ACSP.Sp.Parameter.Depth
