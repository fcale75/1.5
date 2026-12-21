import ACSP.EvenValuation
import ACSP.QuaternionDichotomy
import ACSP.CompletedResidue

/-! # A nonsquare unit and a uniformizer give a division quaternion algebra -/
namespace ACSP.Cayley
open IsLocalRing NumberField IsDedekindDomain HeightOneSpectrum
open scoped Quaternion
noncomputable section
variable {K : Type} [Field K] (R : Subring K) [IsDiscreteValuationRing R]


omit [IsDiscreteValuationRing R] in
theorem odd_order (val : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R) {p : R} (hp : Irreducible p) :
    ¬ Balls.EvenVal R p.val := by
  rintro ⟨u,s,unit,eq⟩
  have ne : p.val ≠ 0 := fun e => hp.ne_zero (Subtype.ext e)
  have ns : s ≠ 0 := fun h => ne (by rw [eq,h]; simp)
  rcases val s with h|h
  · let t : R := ⟨s,h⟩
    have fact : p = (u*t)*t := Subtype.ext (by
      rw [eq,Subring.coe_mul,Subring.coe_mul,pow_two,← mul_assoc])
    have ht := (hp.isUnit_or_isUnit fact).elim isUnit_of_mul_isUnit_right id
    exact hp.not_isUnit (fact.symm ▸ (unit.mul ht).mul ht)
  let t : R := ⟨s⁻¹,h⟩
  have fact : u = p * t^2 := Subtype.ext (by
    rw [Subring.coe_mul,Subring.coe_pow,eq]
    change u.val = u.val * s^2 * (s⁻¹)^2
    rw [inv_pow,mul_inv_cancel_right₀ (pow_ne_zero _ ns)])
  rw [fact] at unit
  exact hp.not_isUnit (isUnit_of_mul_isUnit_left unit)

theorem non_norm [Finite (ResidueField R)] (odd : ringChar (ResidueField R) ≠ 2)
    (val : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ ¬ ∃ x y : K, x^2 - a*y^2 = b := by
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare odd
  obtain ⟨u,rfl⟩ := residue_surjective a
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  have nu : u ≠ 0 := by
    intro e
    apply ha
    rw [e,map_zero]
    exact IsSquare.zero
  refine ⟨u.val,p.val,fun e => nu (Subtype.ext e),fun e => hp.ne_zero (Subtype.ext e),?_⟩
  rintro ⟨x,y,e⟩
  apply odd_order R val hp
  have ns : ¬IsSquare (-(residue R (-u))) := by rwa [map_neg,neg_neg]
  have ev := Balls.binary_even val ns (isUnit_one (M := R)) x y
  simpa only [Subring.coe_one,one_mul,Subring.coe_neg,neg_mul,← sub_eq_add_neg,e] using ev

theorem at_odd_place {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (odd : (2:𝓞 F) ∉ v.asIdeal) :
    ∃ a b : v.adicCompletion F, a ≠ 0 ∧ b ≠ 0 ∧
      ¬ ∃ x y : v.adicCompletion F, x^2 - a*y^2 = b := by
  let O := v.adicCompletionIntegers F
  have : Finite (ResidueField O) :=
    Finite.of_surjective (LocalHamilton.residueEquiv v) (LocalHamilton.residueEquiv v).surjective
  have ch : ringChar (ResidueField O) ≠ 2 := by
    intro eq
    have h : (2 : ResidueField O) = 0 := by
      simpa only [eq,Nat.cast_ofNat] using
        (show (ringChar (ResidueField O) : ResidueField O) = 0 from ringChar.Nat.cast_ringChar)
    exact odd ((LocalHamilton.reduce_zero v 2).mp (by rw [map_ofNat]; exact h))
  let : IsDiscreteValuationRing O.toSubring := inferInstanceAs
    (IsDiscreteValuationRing (v.adicCompletionIntegers F))
  have : Finite (ResidueField O.toSubring) := inferInstanceAs (Finite (ResidueField O))
  exact non_norm O.toSubring ch O.mem_or_inv_mem

end
end ACSP.Cayley
