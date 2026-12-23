import ACSP.HurwitzHeckeBounds
import ACSP.HurwitzRanksFromComparison

/-! # Simultaneous degree eigencharacters at three and five -/
namespace ACSP.Hurwitz.Hecke
open Words FiniteModel ACSP.Hurwitz.Arithmetic groupCohomology
open LevelSpace CentralRestriction
noncomputable section
set_option maxHeartbeats 3000000

theorem prime_three : bounds canonicalThree _ (third_root omegaThree) 3 := by
  have cols := verified_three canonicalThree quotientThree omegaThree (third_root omegaThree)
    rfl split3 matches_split3 (reduction3_on _ (third_root omegaThree) quotientThree)
  have h := from_tables canonicalThree _ (third_root omegaThree) quotientThree omegaThree
    (.inl (ZMod.card 3)) (three_tables canonicalThree quotientThree omegaThree (third_root omegaThree) cols)
  rw [ZMod.card] at h
  exact h

theorem prime_five : bounds canonicalFive _ (fifth_twist omegaFive) 5 := by
  obtain ⟨poly,psi⟩ := fifth_generator omegaFive
  have cols := verified_five canonicalFive (fifth_twist omegaFive) quotientFive omegaFive _
    poly rfl psi split5 matches_split5 (reduction5_on _ (third_root omegaThree) quotientFive)
  have h := from_tables canonicalFive _ (fifth_twist omegaFive) quotientFive omegaFive
    (.inr (ZMod.card 5)) (five_tables canonicalFive quotientFive omegaFive (fifth_twist omegaFive)
      _ poly rfl cols)
  rw [ZMod.card] at h
  exact h

end
end ACSP.Hurwitz.Hecke
