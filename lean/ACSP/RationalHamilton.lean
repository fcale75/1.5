import ACSP.PureGenerators
import ACSP.RamifiedPrime
import ACSP.QuaternionDichotomy
import ACSP.CompletionComparison

/-! # Recognizing Hamilton's algebra by splitting at the odd primes -/
namespace ACSP.Hermitian.QuaternionModel
open NumberField IsDedekindDomain Auxiliary Ternary Matrix
open scoped Quaternion
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} [IsTotallyReal F] [Subsingleton (F →+* ℝ)]

theorem split_norm_equation (away : B.splitAway) {a b : ℚ} (ea : B.a = (a:F)) (eb : B.b = (b:F))
    (na : a ≠ 0) (p : ℕ) [hp : Fact p.Prime] (odd : p ≠ 2) :
    ∃ u v : ℚ_[p], u^2 - (a:ℚ_[p])*v^2 = (b:ℚ_[p]) := by
  let i : ℚ ≃+* F := RingEquiv.ofBijective (algebraMap ℚ F)
    ⟨(algebraMap ℚ F).injective,rational_onto F⟩
  let σ := (algebraMap ℚ ℚ_[p]).comp i.symm.toRingHom
  let v := EmbeddingPrime.place σ
  let ι := algebraMap F (v.adicCompletion F)
  have notMem : (2 : 𝓞 F) ∉ v.asIdeal := by
    intro h
    have dvd := (EmbeddingPrime.nat_mem σ 2).mp (by rw [Nat.cast_ofNat]; exact h)
    exact odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp dvd)
  have n : ι B.a ≠ 0 := by rw [ea,map_ratCast]; exact Rat.cast_ne_zero.mpr na
  obtain ⟨x,y,eq⟩ := (Arithmetic.BinarySplit.norm_or_division (B.localModel ι) n).resolve_right
    (away v notMem)
  obtain ⟨f,_,_,_⟩ := PrimeTopology.padic σ
  change x^2 - ι B.a*y^2 = ι B.b at eq
  rw [ea,eb,map_ratCast,map_ratCast] at eq
  exact ⟨f x,f y,by simpa only [map_sub,map_pow,map_mul,map_ratCast] using congrArg f eq⟩

/-- A definite rational quaternion division algebra split at every odd prime
is Hamilton's algebra. The proof uses the pure norm form and integral
lattices. No local to global classification is assumed. -/
theorem rational_hamilton (σ : F →+* ℝ) (hd : B.definite) (away : B.splitAway) :
    Hamilton F D := by
  obtain ⟨a,ha⟩ := rational_onto F B.a
  obtain ⟨b,hb⟩ := rational_onto F B.b
  change (a:F) = B.a at ha
  change (b:F) = B.b at hb
  obtain ⟨negA,negB⟩ := hd σ
  rw [← ha,map_ratCast,Rat.cast_lt_zero] at negA
  rw [← hb,map_ratCast,Rat.cast_lt_zero] at negB
  obtain ⟨P,_,eq⟩ := pure_basis negA negB (split_norm_equation away ha.symm hb.symm negA.ne)
  let f := Rat.castHom F
  have mat : f.mapMatrix (pureGram a b) = pureGram B.a B.b := by
    rw [← ha,← hb]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pureGram,f]
  have gen : (f.mapMatrix P)ᵀ * pureGram B.a B.b * f.mapMatrix P = 1 := by
    rw [← mat]
    change f.mapMatrix Pᵀ * _ * _ = _
    rw [← map_mul,← map_mul,eq,map_one]
  obtain ⟨e⟩ := hamilton_equiv σ _ gen
  exact ⟨B.equiv.trans e⟩

theorem rational_ramified (σ : F →+* ℝ) (hd : B.definite) (nh : ¬ Hamilton F D) :
    Nonempty (Arithmetic.RamifiedPrime B) :=
  Arithmetic.RamifiedPrime.exists_iff.mpr fun h => nh (rational_hamilton σ hd h)

end
end ACSP.Hermitian.QuaternionModel
