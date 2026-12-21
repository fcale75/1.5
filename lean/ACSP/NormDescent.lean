import ACSP.QuaternionNormSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith

/-!
# Descent for the rational quaternion norm equation

Assume the norm criterion for triples of smaller positive integers
and -1 with at least one positive entry. If a product ab of two
such integers is a square modulo p, write x² - ab = p d with
0 ≤ x < p. Then |d| < p, and the binary norm x² - ab gives
the required representation after division by d.
-/
namespace ACSP.Hermitian.QuaternionModel.Descent
open Represents
noncomputable section

def Small (p : ℕ) (a : ℤ) : Prop := a = -1 ∨ 0 < a ∧ a < p

def Good (p : ℕ) : Prop :=
  ∀ a b c : ℤ, Small p a → Small p b → Small p c →
    (0 < a ∨ 0 < b ∨ 0 < c) → Represents a b c

variable {p : ℕ} {a b c d : ℤ}

theorem Small.ne (ha : Small p a) : (a : ℚ) ≠ 0 := by
  exact_mod_cast (show a ≠ 0 by unfold Small at ha; omega)

theorem Good.product (ih : Good p) (ha : Small p a) (hb : Small p b)
    (hc : Small p c) (hd : Small p d) (pos : 0 < d ∨ 0 < a*b) :
    Represents c (a*b) d := by
  have nz := mul_ne_zero ha.ne hb.ne
  by_cases h : 0 < d
  · exact (((ih c d a hc hd ha (.inr (.inl h))).mul
      (ih c d b hc hd hb (.inr (.inl h)))).exchange nz)
  have hp := pos.resolve_left h
  rcases mul_pos_iff.mp hp with ⟨pa,pb⟩ | ⟨na,nb⟩
  · exact ((ih c d a hc hd ha (.inr (.inr pa))).mul
      (ih c d b hc hd hb (.inr (.inr pb)))).exchange nz
  have ea : a = -1 := ha.resolve_right (fun e => not_lt_of_ge na.le e.1)
  have eb : b = -1 := hb.resolve_right (fun e => not_lt_of_ge nb.le e.1)
  apply Represents.exchange (b := (d : ℚ)) _ nz
  rw [ea,eb,Int.cast_neg,Int.cast_one,neg_mul_neg,one_mul]
  exact Represents.one _ _

theorem Good.signed (ih : Good p) (ha : Small p a) (hb : Small p b) (hc : Small p c)
    (lo : -(p : ℤ) < d) (hi : d < p) (pos : d < 0 → 0 < a*b) :
    Represents c (a*b) d := by
  by_cases h : d < 0
  · have m := ih.product ha hb hc (d := -1) (.inl rfl) (.inr (pos h))
    have n := ih.product ha hb hc (d := -d) (.inr ⟨by omega,by omega⟩) (.inl (by omega))
    simpa using m.mul n
  by_cases z : d = 0
  · subst d
    simpa using Represents.square (c : ℚ) ((a : ℚ)*b) 0
  exact ih.product ha hb hc (.inr ⟨by omega,hi⟩) (.inl (by omega))

theorem product_bounds (hp : 2 ≤ p) (ha : Small p a) (hb : Small p b) :
    1 - (p : ℤ) ≤ a*b ∧ a*b ≤ ((p : ℤ)-1)^2 := by
  have two : (2 : ℤ) ≤ p := by exact_mod_cast hp
  rcases ha with rfl|⟨pa,la⟩ <;> rcases hb with rfl|⟨pb,lb⟩
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  have z := mul_le_mul (show a ≤ (p:ℤ)-1 by omega) (show b ≤ (p:ℤ)-1 by omega)
    pb.le (by omega)
  constructor <;> nlinarith

theorem Good.residue [Fact p.Prime] (ih : Good p) (ha : Small p a) (hb : Small p b)
    (hc : Small p c) (sq : IsSquare ((a : ZMod p)*b)) :
    Represents c p (a*b) := by
  obtain ⟨r,hr⟩ := sq
  let x : ℤ := r.val
  have hx : (x : ZMod p) = r := by simp [x]
  have hp := (Fact.out : p.Prime).two_le
  have div : (p : ℤ) ∣ x^2 - a*b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hx,hr,pow_two,sub_self]
  obtain ⟨d,hd⟩ := div
  have ee : (x : ℚ)^2 - (a : ℚ)*b = (p : ℚ)*d := by exact_mod_cast hd
  by_cases z : d = 0
  · rw [z,Int.cast_zero,mul_zero,sub_eq_zero] at ee
    rw [← ee]
    exact Represents.square _ _ _
  have lx : 0 ≤ x := Int.natCast_nonneg _
  have ux : x ≤ (p : ℤ)-1 := by have := r.val_lt; unfold x; omega
  obtain ⟨l,u⟩ := product_bounds hp ha hb
  have pp : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have lo : -(p : ℤ) < d := by
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_left e (show (0 : ℤ) ≤ p by omega)]
  have hi : d < p := by
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_left e (show (0 : ℤ) ≤ p by omega)]
  have t := ih.signed ha hb hc lo hi (fun h => by
    nlinarith [mul_neg_of_pos_of_neg (show (0 : ℤ) < p by omega) h])
  have repr := Represents.diff (c : ℚ) ((a : ℚ)*b) x
  rw [ee,mul_comm (p : ℚ)] at repr
  exact (repr.cancel t (by exact_mod_cast z)).exchange (by exact_mod_cast (show p ≠ 0 by omega))

end
end ACSP.Hermitian.QuaternionModel.Descent
