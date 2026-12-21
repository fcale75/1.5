import ACSP.ParityComparison
import ACSP.CompletedResidue

/-! # The rational prime is a uniformizer when the ramification index is one -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

open IsLocalRing
local notation "κᵥ" => ResidueField (v.adicCompletionIntegers F)
namespace AtOdd
variable (v)


def rationalPrime : Ideal ℤ := Ideal.span {((below v : ℕ):ℤ)}

theorem liesOver : v.asIdeal.LiesOver (rationalPrime v) := by
  have nz : ((below v : ℕ):ℤ) ≠ 0 := by exact_mod_cast (below_prime v).ne_zero
  have hp : (rationalPrime v).IsPrime := (Ideal.span_singleton_prime nz).mpr
    (Nat.prime_iff_prime_int.mp (below_prime v))
  have ne : rationalPrime v ≠ ⊥ := by simp [rationalPrime,(below_prime v).ne_zero]
  rw [Ideal.liesOver_iff]
  apply (hp.isMaximal ne).eq_of_le (Ideal.IsPrime.ne_top inferInstance)
  rw [rationalPrime,Ideal.span_singleton_le_iff_mem,Ideal.mem_under,map_natCast]
  exact below_mem v

theorem norm_prime : Ideal.absNorm v.asIdeal = below v ^ v.asIdeal.inertiaDeg ℤ := by
  let _ := liesOver v
  have p : Ideal.absNorm (rationalPrime v) = below v := by simp [rationalPrime]
  rw [← Ideal.absNorm_pow_inertiaDeg (rationalPrime v) v.asIdeal,p]

theorem rational_value : Valued.v (below v : Kᵥ) =
    WithZero.exp (-(v.asIdeal.ramificationIdx ℤ : ℤ)) := by
  let _ := liesOver v
  have nz : (below v : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (below_prime v).ne_zero
  have eq : (rationalPrime v).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(below v : 𝓞 F)} := by
    rw [rationalPrime,Ideal.map_span,Set.image_singleton,map_natCast]
  have ne : (rationalPrime v).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by rw [eq]; simp [nz]
  have h := LocalHamilton.valued_integer v (below v : 𝓞 F)
  rw [map_natCast,v.intValuation_eq_exp_neg_multiplicity nz] at h
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (rationalPrime v) v.asIdeal ne,eq]
  exact h

theorem prime_generator :
    ∃ u : Kᵥˣ, Valued.v u.val = WithZero.exp (-1 : ℤ) ∧
      (v.asIdeal.ramificationIdx ℤ = 1 → u.val = (below v : Kᵥ)) := by
  by_cases e : v.asIdeal.ramificationIdx ℤ = 1
  · refine ⟨Units.mk0 (below v : Kᵥ) (Nat.cast_ne_zero.mpr (below_prime v).ne_zero),?_,fun _ => rfl⟩
    simpa only [Units.val_mk0,e,Nat.cast_one] using rational_value v
  obtain ⟨u,h⟩ := LocalGroups.Standard.exists_uniformizer v
  exact ⟨u,h,fun h' => (e h').elim⟩

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

