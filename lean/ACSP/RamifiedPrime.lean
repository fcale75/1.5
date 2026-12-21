import ACSP.CompletedDivision
import ACSP.LocalInvariants
import ACSP.DivisionCoordinates

/-! # From a ramified prime ideal to the local model at that prime -/
namespace ACSP.Arithmetic
open NumberField IsDedekindDomain Hermitian Hermitian.QuaternionModel OddDivision
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D}

structure RamifiedPrime (B : QuaternionModel F D) where
  v : Balls.Place F
  odd : (2 : 𝓞 F) ∉ v.asIdeal
  division : B.divisionAt v

namespace RamifiedPrime

theorem exists_iff : Nonempty (RamifiedPrime B) ↔ ¬ B.splitAway := by
  constructor
  · rintro ⟨p⟩ h
    exact h p.v p.odd p.division
  intro h
  by_contra ne
  exact h fun v hv div => ne ⟨⟨v,hv,div⟩⟩

variable (r : RamifiedPrime B)
local notation "K" => r.v.adicCompletion F
local notation "k" => (𝓞 F) ⧸ r.v.asIdeal

abbrev p := ringChar k

theorem prime : r.p.Prime := CharP.char_is_prime k r.p

theorem over : (r.p : 𝓞 F) ∈ r.v.asIdeal := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_natCast]
  exact CharP.cast_eq_zero k r.p

theorem prime_odd : Odd r.p := by
  apply r.prime.odd_of_ne_two
  intro h
  have mem := r.over
  rw [h,Nat.cast_ofNat] at mem
  exact r.odd mem

theorem decay : ‖(r.p : K)‖ < 1 := by
  have h := (FinitePlace.norm_lt_one_iff_mem F r.v _).mpr r.over
  change ‖algebraMap F K (algebraMap (𝓞 F) F (r.p : 𝓞 F))‖ < 1 at h
  rw [map_natCast,map_natCast] at h
  exact h

def completion : CompletedDivision B K where
  σ := algebraMap F K
  division := r.division

def ramified : Ramified B K r.completion.Carrier :=
  r.completion.ramified r.prime r.prime_odd r.decay

def coordinate : r.completion.Carrier ≃ₐ[K] B.completed r.v := r.completion.model.equiv

private theorem coordinate_cont {P Q : Type} [NontriviallyNormedField P] [CompleteSpace P]
    [NormedRing Q] [NormedAlgebra P Q] [FiniteDimensional P Q] [StarRing Q]
    (C : QuaternionModel P Q) : Continuous C.equiv ∧ Continuous C.equiv.symm :=
  ⟨C.equiv.toLinearEquiv.toContinuousLinearEquiv.continuous,
    C.equiv.symm.toLinearEquiv.toContinuousLinearEquiv.continuous⟩

def model : DivisionModel r.ramified where
  v := r.v
  over := r.over
  e := r.coordinate.toRingEquiv
  ct := (coordinate_cont r.completion.model).1
  inverse := (coordinate_cont r.completion.model).2
  st := r.completion.model.conj
  scalar _ := r.coordinate.commutes _

end RamifiedPrime
end
end ACSP.Arithmetic
