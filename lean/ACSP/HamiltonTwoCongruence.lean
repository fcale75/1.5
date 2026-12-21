import ACSP.HamiltonTwoLevel
import ACSP.OddCancellation

/-!
# Choosing the whole level above two

A small enough congruence in the original Hermitian space implies
that (g-1)/2^c has an odd denominator in any full additive subgroup
of the rational matrix algebra.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (B : QuaternionModel F D) (b : Basis J ℚ F) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)

variable (ha : B.a = -1) (hb : B.b = -1)

set_option maxHeartbeats 800000 in
theorem two_congruence (H : AddSubgroup (Mat)) (full : Submodule.span ℚ (H : Set (Mat)) = ⊤)
    (c : ℕ) :
    ∃ K : ∀ v : Pl, (2 : 𝓞 F) ∈ v.asIdeal → OpenSubgroup ((L).G v),
      (∀ v h, IsCompact (K v h : Set ((L).G v))) ∧
      ∀ g : G, (∀ v h, (δ) g v ∈ K v h) →
        ∃ u : Mat, OddIntegral H u ∧ (2^c : ℕ) • u = Hamilton.action b ha hb d g - 1 := by
  obtain ⟨n,_,test⟩ := at_two_test H full (rebuild (I := I) B b)
  choose K cp mem using fun v : Pl => small_at B b d v (2^c*n)
  refine ⟨fun v _ => K v,fun v _ => cp v,?_⟩
  intro g hg
  let y (i : Positions I J) := difference B b d g i / (2^c:F)
  have localAt (i : Positions I J) : AtTwo (y i / (n:F)) := by
    intro v h
    have e := mem v g (hg v h) i
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,y,div_div_eq_mul_div,
      div_div] using e
  have eq : (2^c : ℕ) • y = difference B b d g := by
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)
  exact ⟨_,test y localAt,by rw [← map_nsmul,eq,rebuild_difference B b d ha hb]⟩

end
end ACSP.Arithmetic.HamiltonSplit
