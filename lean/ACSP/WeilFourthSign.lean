import ACSP.WeilIsometry

/-! Reduction modulo the ideal (2) retains more information than
reduction to the residue field. In particular it distinguishes a
primitive fourth root of unity from one. -/
namespace ACSP.Theta
open IsLocalRing
variable {G R : Type} [Group G] [Group.IsPerfect G] [CommRing R]

theorem perfect_mod_two (r : G → R) (one : r 1 = 1)
    (mul : ∀ g h, (2:R) ∣ r (g*h) - r g * r h) (g : G) : (2:R) ∣ r g - 1 := by
  let J := Ideal.span ({2} : Set R)
  let q := Ideal.Quotient.mk J
  let μ : G →* R ⧸ J := {
    toFun := fun h => q (r h)
    map_one' := by rw [one,map_one]
    map_mul' x y := by
      change q (r (x*y)) = q (r x) * q (r y)
      rw [← map_mul]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (mul x y)) }
  have e : μ.toHomUnits g = 1 :=
    Abelianization.commutator_subset_ker μ.toHomUnits Group.IsPerfect.mem_commutator
  have eq : q (r g) = 1 := congrArg Units.val e
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (eq.trans (map_one q).symm))

theorem fourth_sign [IsDomain R] [CharZero R] [IsLocalRing R] [CharP (ResidueField R) 2]
    (z : R) (four : z^4 = 1) (two : (2:R) ∣ z-1) : z = 1 ∨ z = -1 := by
  have sq : z^2 = 1 ∨ z^2 = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← pow_mul,one_pow]
    exact four
  rcases sq with h|h
  · exact sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm)
  obtain ⟨c,hc⟩ := two
  have impossible : 2 * (1 + 2 * (c + c^2)) = (0:R) := by
    linear_combination h - (z + 1 + 2*c) * hc
  have p := congrArg (residue R) ((mul_eq_zero.mp impossible).resolve_left two_ne_zero)
  have e : (2 : ResidueField R) = 0 := by simpa using CharP.cast_eq_zero (ResidueField R) 2
  simp [map_ofNat,e] at p

end ACSP.Theta
