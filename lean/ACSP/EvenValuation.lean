import ACSP.BallPhases

/-!
# The binary norm form at an inert prime

Factor out the square of the coordinate of smaller valuation. The
remaining factor reduces to a nonzero element since the negative
of the coefficient is nonsquare in the residue field.
-/
namespace ACSP.Balls
open IsLocalRing
noncomputable section
variable {P : Type} [Field P] {O : Subring P}

/-- The value is zero or a unit times a square. -/
def EvenVal (O : Subring P) (z : P) : Prop :=
  ∃ (u : O) (s : P), IsUnit u ∧ z = (u:P)*s^2

theorem EvenVal.even {z : P} (h : EvenVal O z) (nz : z ≠ 0) (v : P → ℤ)
    (mul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y)
    (unit : ∀ x : O, IsUnit x → v x = 0) : Even (v z) := by
  obtain ⟨u,s,hu,rfl⟩ := h
  have nu := left_ne_zero_of_mul nz
  have ns := right_ne_zero_of_mul nz
  have ne := fun e : s = 0 => ns (by rw [e]; simp)
  rw [mul _ _ nu ns,unit _ hu,zero_add,sq,mul _ _ ne ne]
  exact ⟨_,rfl⟩

variable [IsLocalRing O]

private theorem anisotropic {a : O} (ns : ¬IsSquare (-(residue O a)))
    {x y : ResidueField O} (some : x ≠ 0 ∨ y ≠ 0) : x^2 + residue O a * y^2 ≠ 0 := by
  intro eq
  by_cases h : y = 0
  · have nx := some.resolve_right (not_not.mpr h)
    exact pow_ne_zero 2 nx (by simpa [h] using eq)
  apply ns
  refine (isSquare_iff_exists_sq _).mpr ⟨x/y,?_⟩
  rw [div_pow,eq_div_iff (pow_ne_zero 2 h),neg_mul]
  exact (eq_neg_of_add_eq_zero_left eq).symm

theorem binary_even (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O) {a : O}
    (ns : ¬IsSquare (-(residue O a))) {c : O} (unit : IsUnit c) (x y : P) :
    EvenVal O (c.val * (x^2 + a.val*y^2)) := by
  have left (t : O) (e : y = t.val*x) : EvenVal O (c.val * (x^2 + a.val*y^2)) := by
    refine ⟨c*(1+a*t^2),x,unit.mul ((residue_ne_zero_iff_isUnit _).mp ?_),?_⟩
    · rw [map_add,map_one,map_mul,map_pow]
      simpa only [one_pow] using anisotropic ns (x := 1) (y := residue O t) (.inl one_ne_zero)
    · simp only [Subring.coe_mul,Subring.coe_add,Subring.coe_one,Subring.coe_pow,e]
      ring
  have right (t : O) (e : x = t.val*y) : EvenVal O (c.val * (x^2 + a.val*y^2)) := by
    refine ⟨c*(t^2+a),y,unit.mul ((residue_ne_zero_iff_isUnit _).mp ?_),?_⟩
    · rw [map_add,map_pow]
      simpa only [one_pow,mul_one] using
        anisotropic ns (x := residue O t) (y := 1) (.inr one_ne_zero)
    · simp only [Subring.coe_mul,Subring.coe_add,Subring.coe_pow,e]
      ring
  by_cases nx : x = 0
  · exact right 0 (by simp [nx])
  by_cases ny : y = 0
  · exact left 0 (by simp [ny])
  rcases val (y/x) with h|h
  · exact left ⟨_,h⟩ (div_mul_cancel₀ y nx).symm
  · rw [inv_div] at h
    exact right ⟨_,h⟩ (div_mul_cancel₀ x ny).symm

end
end ACSP.Balls
