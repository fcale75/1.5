import ACSP.CompletedResidue

/-! The integral coefficients of the reversing matrix at an odd place.
Lift a nonzero coordinate of a solution in the residue field. -/
namespace ACSP.LocalHamilton
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
variable {F : Type} [Field F] [NumberField F] (v : Balls.Place F)
local notation "O" => (v.adicCompletionIntegers F)

theorem odd_squares (hv : (2 : 𝓞 F) ∉ v.asIdeal) :
    ∃ a b : O, a^2 + b^2 = -1 := by
  have := henselian v
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Finite.of_equiv _ (residueEquiv v).toEquiv
  have two : (2 : ResidueField O) ≠ 0 := by
    simpa only [map_ofNat] using mt (reduce_zero v 2).mp hv
  have := Fintype.ofFinite (ResidueField O)
  obtain ⟨_,prime,_⟩ := FiniteField.card (ResidueField O) (ringChar (ResidueField O))
  let _ : NeZero (ringChar (ResidueField O)) := ⟨prime.ne_zero⟩
  obtain ⟨x,y,h⟩ := CharP.sq_add_sq (ResidueField O) (ringChar (ResidueField O)) (-1)
  rw [Int.cast_neg,Int.cast_one] at h
  by_cases nx : (x : ResidueField O) = 0
  · have ny : (y : ResidueField O) ≠ 0 := fun z => by simp [nx,z] at h
    exact lift_sum O two y x ((add_comm _ _).trans h) ny
  exact lift_sum O two x y h nx

end
end ACSP.LocalHamilton
