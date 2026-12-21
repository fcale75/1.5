import ACSP.CentralSplitPlane

/-! # Avoiding a finite set of places in the three auxiliary primes -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M} {U : OpenSubgroup M.H}
local notation "Pl" => HeightOneSpectrum (𝓞 F)


theorem cofinite_above {P : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → ∀ x : Place B ℚ_[p], P x.prime := by
  have fin : {v | ¬ P v}.Finite := mem_cofinite.mp h
  obtain ⟨b,hb⟩ := (fin.image FiniteIsometries.below).bddAbove
  refine ⟨b,?_⟩
  intro p hp gt x
  by_contra bad
  have le : FiniteIsometries.below x.prime ≤ b := hb ⟨x.prime,bad,rfl⟩
  have dvd : p ∣ FiniteIsometries.below x.prime :=
    (EmbeddingPrime.nat_mem x.σ _).mp (FiniteIsometries.below_mem x.prime)
  exact gt.not_ge ((Nat.le_of_dvd (FiniteIsometries.below_prime x.prime).pos dvd).trans le)

namespace AmbientPlane.LocalActions
theorem AuxiliaryPrimes.avoiding {P : HeightOneSpectrum (𝓞 F) → Prop}
    (h : ∀ᶠ v in cofinite, P v) (ℓ : ℕ) [Fact ℓ.Prime] (b : ℕ) :
    ∃ A : AuxiliaryPrimes B ℓ, b < A.t ∧ P A.w.prime ∧ P A.x.prime ∧ ∀ i, P (A.v i).prime := by
  obtain ⟨c,hc⟩ := cofinite_above (B := B) h
  obtain ⟨A,gt⟩ := AuxiliaryPrimes.above B ℓ (max b c)
  obtain ⟨big,avoid⟩ := max_lt_iff.mp gt
  exact ⟨A,big,hc _ (avoid.trans A.tm) A.w,hc _ ((avoid.trans A.tm).trans A.mn) A.x,
    fun i => hc _ avoid (A.v i)⟩

end AmbientPlane.LocalActions
end
end ACSP.Arithmetic
