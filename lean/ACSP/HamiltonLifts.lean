import ACSP.HamiltonResidue
import Mathlib.RingTheory.Henselian

/-!
# Two Hensel lifts for a + bζ

At a place above two all residue elements are squares. Freezing
a nonzero square root in one variable makes the derivative in
the other a unit. This gives every unit as a norm. A primitive
cube root in the residue field also lifts to a zero of the norm.
-/
namespace ACSP.LocalHamilton
open IsLocalRing Polynomial
noncomputable section
variable {R : Type} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]

theorem lift_quadratic (u v : R) (x : ResidueField R)
    (h : x^2 + (residue R u * x + residue R v) = 0) (nz : 2*x + residue R u ≠ 0) :
    ∃ a : R, a^2 + (u*a + v) = 0 := by
  let f : R[X] := X^2 + (C u * X + C v)
  have mf : f.Monic := by
    apply monic_X_pow_add
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (degree_mul_le _ _)
      apply lt_of_le_of_lt (add_le_add_left degree_C_le _)
      rw [degree_X,zero_add]
      norm_num
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  obtain ⟨b,rfl⟩ := residue_surjective x
  have root : f.eval b ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simpa [f] using h
  have unit : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval b)) := by
    change IsUnit (residue R (f.derivative.eval b))
    rw [isUnit_iff_ne_zero]
    simpa [f,derivative_pow,map_ofNat] using nz
  obtain ⟨a,ha,_⟩ := HenselianRing.is_henselian f mf b root unit
  exact ⟨a,by simpa [Polynomial.IsRoot,f] using ha⟩

variable [Finite (ResidueField R)] [CharP (ResidueField R) 2]

omit [Finite (ResidueField R)] in
theorem lift_binary (a t : R) (x : ResidueField R) (ha : residue R a ≠ 0)
    (h : binary x (residue R a) = residue R t) : ∃ b, binary b a = t := by
  obtain ⟨b,hb⟩ := lift_quadratic (-a) (a^2-t) x (by
    rw [map_neg,map_sub,map_pow]
    unfold binary at h
    linear_combination h) (by
      have e : (2 : ResidueField R) = 0 := by simpa using CharP.cast_eq_zero (ResidueField R) 2
      rw [e,zero_mul,zero_add,map_neg]
      exact neg_ne_zero.mpr ha)
  exact ⟨b,by unfold binary; linear_combination hb⟩

theorem norm_unit (u : Rˣ) : ∃ a b : R, binary a b = u.val := by
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp
    (FiniteField.isSquare_of_char_two (ringChar.eq (ResidueField R) 2) (residue R u.val))
  have nz : x ≠ 0 := by
    intro e
    exact (residue_ne_zero_iff_isUnit _).mpr u.isUnit (by rw [hx,e]; simp)
  obtain ⟨a,rfl⟩ := residue_surjective x
  obtain ⟨b,hb⟩ := lift_binary a u.val 0 nz (by simp [binary,hx])
  exact ⟨b,a,hb⟩

theorem even_residue {f : ℕ} (card : Nat.card (ResidueField R) = 2^f) (even : Even f) :
    ¬ Anisotropic R := by
  obtain ⟨x,hx⟩ := has_root card even
  obtain ⟨a,ha⟩ := lift_binary (1:R) 0 x (by simp) (by simpa only [map_zero,map_one] using hx)
  intro h
  exact one_ne_zero (h a 1 0 0 (by rw [ha]; simp [binary])).2.1

end
end ACSP.LocalHamilton
