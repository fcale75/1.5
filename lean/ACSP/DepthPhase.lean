import ACSP.DepthLattices

/-! # Modulation by the support lattice detects the dual lattice -/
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

include A in
omit [DecidableEq I] [CharZero P] [ProperSpace P] [CharP k 2] in
theorem phase {u x : I → P} (a : Large O s u) (b : Small O c s x) :
    ψ (2*c.val * (u ⬝ᵥ x)) = 1 := by
  apply A.trivial
  rw [dotProduct,Finset.mul_sum]
  apply O.sum_mem
  intro j _
  rw [show 2*c.val*(u j*x j) = 2*(u j/s.val)*(c.val*s.val*x j) by field_simp]
  exact O.mul_mem (O.mul_mem (by simp) (a j)) (b j)

include A in
omit [ProperSpace P] [CharP k 2] in
theorem detected {x : I → P}
    (h : ∀ u : I → P, Large O s u → ψ (2*c.val * (u ⬝ᵥ x)) = 1) :
    Small O c s x := by
  intro j
  apply A.detect
  intro b hb
  let u : I → P := Pi.single j (s.val*((2:P)⁻¹*b))
  have big : Large O s u := by
    intro l
    by_cases ne : l = j
    · subst l
      simp only [u,Pi.single_eq_same,mul_div_cancel_left₀ _ s.ne_zero]
      exact O.mul_mem A.half hb
    simp [u,Pi.single_eq_of_ne ne]
  have e := h u big
  rw [show 2*c.val * (u ⬝ᵥ x) = c.val*s.val*x j*b by
    rw [show u = Pi.single j (s.val*((2:P)⁻¹*b)) from rfl,single_dotProduct]
    field_simp] at e
  exact e

def Shift (A : Base O ψ) (c : Pˣ) (u v : I → P) :=
  S (A.lc (2*c.val)) (Sum.elim u v) 0

omit [CharZero P] [ProperSpace P] [CharP k 2] [DecidableEq I] in
theorem shift_eval (u v : I → P) (f : W) (x : I → P) :
    (Shift A c u v f).val x =
      (ψ (2*c.val*(u ⬝ᵥ (x - (2:P)⁻¹ • v))) : k)*f.val (x-v) := by
  rw [Shift,apply_pair,zero_add]
  rfl

omit [CharZero P] [ProperSpace P] [CharP k 2] [DecidableEq I] in
theorem translation (v : I → P) (f : W) (x : I → P) :
    (Shift A c 0 v f).val x = f.val (x-v) := by
  rw [shift_eval,zero_dotProduct,mul_zero,A.trivial _ O.zero_mem,Units.val_one,one_mul]

end
end ACSP.Sp.Parameter.Depth
