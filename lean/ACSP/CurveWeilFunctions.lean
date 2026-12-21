import ACSP.CurvePullLifts

/-! # Computing the commutator by values of functions on the curve -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

def atPoint (z : Space k n) : Points k → k
  | .zero => 0
  | .some x y _ => read z x y

omit [CharP k 2] in
theorem at_zero_iff (z : Space k n) {P : Points k} (nz : P ≠ 0) :
    atPoint z P = 0 ↔ vanishes z P := by
  cases P with
  | zero => exact (nz rfl).elim
  | some x y h => rfl

omit [CharP k 2] in
theorem at_scaled (z : Space k n) (P : Points k) (c : k) :
    atPoint (c • z) P = c * atPoint z P := by
  cases P with
  | zero => exact (mul_zero _).symm
  | some x y h => exact read_scale z _ _ _

omit [CharP k 2] in
theorem at_move {u P : Points k} {T : Space k n ≃ₗ[k] Space k n} (m : Moves u T)
    (a : P ≠ 0) (b : P+u ≠ 0) (z : Space k n) :
    atPoint (T z) P = atPoint (T (one k n)) P * atPoint z (P+u) := by
  let c := atPoint z (P+u)
  have h : vanishes (z - c • one k n) (P+u) := by
    rw [← at_zero_iff _ b]
    unfold c
    cases e : P+u with
    | zero => exact (b e).elim
    | some x y g =>
      simp only [atPoint,read_sub,read_scale,read_one,mul_one,sub_self]
  have v := (at_zero_iff _ a).mpr ((m _ P).mpr h)
  rw [map_sub,map_smul] at v
  have eq : atPoint (T z) P = c * atPoint (T (one k n)) P := by
    cases P with
    | zero => exact (a rfl).elim
    | some x y g =>
      rw [atPoint,read_sub,read_scale,sub_eq_zero] at v
      exact v
  exact eq.trans (mul_comm _ _)

def singleZero (z : Space k n) (u : Points k) : Prop :=
  ∀ P, vanishes z P ↔ P+u = 0

variable [IsAlgClosed k]

theorem single_multiple {u : Points k} {T : Space k n ≃ₗ[k] Space k n} (m : Moves u T)
    {z : Space k n} (s : singleZero z u) : ∃ c : kˣ, z = c.val • T (one k n) := by
  obtain ⟨c,e⟩ := affine_unit (z := T.symm z) (by
    intro x y h zero
    have v : vanishes (T.symm z) (.some x y h) := zero
    rw [m.back,s,sub_add_cancel] at v
    exact Point.some_ne_zero h v)
  exact ⟨c,by rw [← map_smul,← e,T.apply_symm_apply]⟩

end
end ACSP.Inversion.HamiltonCurve.Pole
