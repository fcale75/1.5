import ACSP.DepthAverage
import ACSP.DepthThreeConstants

/-! # Principal dimensions at an odd place, including ramified completions -/
namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    (i : I) {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Weil
variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : GroupSp I (v.adicCompletion F) →* V ≃ₗ[k] V)
    (U : Submodule k V)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ Fintype.card I
variable (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (fin : ∀ j : ℕ, 0 < j →
      FiniteDimensional k (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^j) ρ))
    (vis : Visible v A i ρ)

include p sm A in
theorem local_average : Average (R).toSubring π ρ := by
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite (ResidueField (R))
  obtain ⟨r,cp,n,pr,card⟩ := FiniteField.card' (ResidueField (R))
  have ne : r ≠ 2 := by
    rw [← ringChar.eq (ResidueField (R)) r]
    exact Gauss.Reduction.odd (O := (R).toSubring) (residue (R)) A
  have unit : (r:k) ≠ 0 := fun e =>
    ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp
      ((CharP.cast_eq_zero_iff k 2 r).mp e)).symm
  have lt : Valued.v π.val < 1 := by
    rw [p,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
    decide
  let a : R := ⟨π.val,lt.le⟩
  have dvd : a ∣ (r : R) := by
    rw [(adicCompletionIntegers.integers F v).dvd_iff_le]
    change Valued.v (r : R).val ≤ Valued.v π.val
    rw [p]
    have mem : (r : R) ∈ maximalIdeal (R) := by
      rw [← residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero]
    simpa using (LocalHamilton.power v (r : R) 1).mp (by simpa using mem)
  exact average_of_smooth A.integral lt.le (Valued.toNormedField.norm_lt_one_iff.mpr lt)
    dvd unit ρ sm

include p sm fin vis in
theorem smooth_tower :
    ∃ (a : ℕ) (b : ℕ → ℕ), ∀ j : ℕ, 0 < j →
      finrank k (fixedSpace (R).toSubring (π.val^j) ρ) =
        a + ((Q₀)^j-1)/2*b (j%2) + ((Q₀)^(j-1)-1)/2*b ((j-1)%2) :=
  three_constants v A i p ρ (local_average v A p ρ sm) fin vis

end
end ACSP.Sp.Parameter.Depth
