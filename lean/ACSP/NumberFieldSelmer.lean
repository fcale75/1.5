import ACSP.EvenSquareClasses
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# The finite list of square classes for a number field

For the square class quotient this is the n = 2 case of the
finiteness assertion in Mathlib's definition of the Selmer group.
The class group and the unit group inputs are the number field
theorems in Mathlib.
-/
namespace ACSP.SquareClasses
open NumberField IsDedekindDomain
noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem number_field {C : Type} [CommGroup C] (χ : Kˣ →* C) (sq : ∀ x, χ x ^ 2 = 1)
    {S : Set (HeightOneSpectrum (𝓞 K))} (fin : S.Finite) :
    (χ '' evenAway K S).Finite := by
  let _ : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  exact finite_away χ sq fin

def squareClass (K : Type) [Field K] := QuotientGroup.mk' (powMonoidHom 2 : Kˣ →* Kˣ).range

omit [NumberField K] in
theorem squareClass_sq (x : Kˣ) : squareClass K x ^ 2 = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩

theorem selmer_mem (x : Kˣ) (S : Set (HeightOneSpectrum (𝓞 K))) :
    squareClass K x ∈ selmerGroup (S := S) (K := K) (n := 2) ↔ x ∈ evenAway K S := by
  have eq (v : HeightOneSpectrum (𝓞 K)) :
      v.valuationOfNeZeroMod 2 (squareClass K x) = 1 ↔ Even (v.valuationOfNeZero x).toAdd := by
    change (((v.valuationOfNeZero x).toAdd : ℤ) : ZMod 2) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,even_iff_two_dvd,Nat.cast_ofNat]
  exact forall_congr' fun v => forall_congr' fun _ => eq v

theorem finite_selmer {S : Set (HeightOneSpectrum (𝓞 K))} (fin : S.Finite) :
    Finite (selmerGroup (S := S) (K := K) (n := 2)) := by
  have h := number_field (K := K) (C := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range)
    (squareClass K) (squareClass_sq (K := K)) fin
  refine Set.Finite.to_subtype (h.subset ?_)
  intro x hx
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact ⟨y,(selmer_mem y S).mp hx,rfl⟩

end
end ACSP.SquareClasses
