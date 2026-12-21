import ACSP.UnitaryDepth
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The three residual parameters in Lemma 4.4

For one linear factor the trace-zero character fixes the full trace
matrix up to a scalar. The value on E₃₃ determines that scalar. No
division by the dimension is involved.
-/
namespace ACSP.Picard
open Matrix Shear Multiplicative
open scoped Matrix

variable {t : ℕ} [Fact t.Prime] {k : Type*} [Field k]
    {ψ : ZMod t → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ x, ψ x ≠ 1)

include add in
theorem power (m : ℕ) (a : ZMod t) : ψ ((m:ZMod t) * a) = ψ a ^ m := by
  induction m with
  | zero => simp [Duality.zero add]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,add,ih,pow_succ]

include add nt in
theorem injective : Function.Injective ψ := by
  intro a b e
  apply pair_separates add nt
  intro x
  have h := power add x.val
  rw [ZMod.natCast_zmod_val] at h
  rw [h,h,e]

include add nt in
theorem primitive : IsPrimitiveRoot (ψ 1 : k) t := by
  have prime := Fact.out (p := t.Prime)
  rw [IsPrimitiveRoot.iff prime.pos]
  constructor
  · rw [← Units.val_pow_eq_pow_val,← power add,ZMod.natCast_self,zero_mul,Duality.zero add]
    rfl
  intro m pos lt e
  have z : ψ ((m:ZMod t) * 1) = ψ 0 := by
    rw [power add,Duality.zero add]
    exact Units.ext e
  have eq := injective add nt z
  rw [mul_one,ZMod.natCast_eq_zero_iff] at eq
  exact lt.not_ge (Nat.le_of_dvd pos eq)

include add nt in
theorem linear {χ : ZMod t → kˣ} (hχ : ∀ a b, χ (a+b) = χ a * χ b) :
    ∃ c, ∀ a, χ a = ψ (c * a) := by
  have root : (χ 1 : k) ^ t = 1 := by
    rw [← Units.val_pow_eq_pow_val,← power hχ,ZMod.natCast_self,zero_mul,Duality.zero hχ]
    rfl
  obtain ⟨m,_,eq⟩ := (primitive add nt).eq_pow_of_pow_eq_one root
  have h : χ 1 = ψ m := by
    rw [← mul_one (m : ZMod t),power add]
    exact Units.ext eq.symm
  refine ⟨m,fun a => ?_⟩
  calc
    χ a = χ ((a.val:ZMod t)*1) := by rw [ZMod.natCast_zmod_val,mul_one]
    _ = ψ (m * a) := by rw [power hχ,h,← power add,ZMod.natCast_zmod_val,mul_comm]

def roots (c : ZMod t) : Fin 3 → ZMod t := ![c+1,c-1,c]

theorem distinct [NeZero (2 : ZMod t)] (c : ZMod t) : Function.Injective (roots c) := by
  have diff : c + 1 ≠ c - 1 := by
    intro e
    have z : (1 : ZMod t) = -1 := add_left_cancel (e.trans (sub_eq_add_neg _ _))
    exact NeZero.ne (2:ZMod t) (by rw [← one_add_one_eq_two,← eq_neg_iff_add_eq_zero]; exact z)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [roots,diff,Ne.symm diff]
  intro e
  have a := sub_eq_iff_eq_add.mp e.symm
  exact one_ne_zero (add_left_cancel (a.symm.trans (add_zero c).symm))

theorem trace_formula (c : ZMod t) (X : Mat (ZMod t)) :
    trace (diagonal (roots c) * X) = (X 0 0 - X 1 1) + c * trace X := by
  simp [Matrix.trace,Fin.sum_univ_three,diagonal_mul,roots]
  ring

include add nt in
theorem extend {χ : Mat (ZMod t) → kˣ} (hχ : ∀ A B, χ (A+B) = χ A * χ B)
    (onSL : ∀ A, trace A = 0 → χ A = ψ (A 0 0 - A 1 1)) :
    ∃ c, ∀ X, χ X = ψ (trace (diagonal (roots c) * X)) := by
  let e := fun a : ZMod t => (single 2 2 a : Mat (ZMod t))
  have eh (a b) : e (a+b) = e a + e b := single_add _ _ _ _
  obtain ⟨c,hc⟩ := linear add nt (χ := χ ∘ e) (fun a b => by simp only [Function.comp_apply,eh,hχ])
  refine ⟨c,fun X => ?_⟩
  let D := e (trace X)
  have zero : trace (X-D) = 0 := by simp [D,e]
  have val : χ D = ψ (c * trace X) := hc _
  have eq := hχ (X-D) D
  rw [sub_add_cancel,onSL _ zero,val] at eq
  rw [eq,trace_formula,add]
  simp [D,e]

end ACSP.Picard
