import ACSP.RayIdealLift

/-! # Ideal coefficients for a quadratic character of the norm quotient -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Hecke QuadraticForms FiniteIdeles SquareClasses
open scoped Classical nonZeroDivisors NumberField.AdeleRing
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)
local notation "Ad" => 𝔸ᶠ[K]ˣ
local notation "A₀" => (Ideal (𝓞 K))⁰
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion K v
local notation "ιᵥ" v:max => algebraMap K (HeightOneSpectrum.adicCompletion K v)
variable {S : Set (HeightOneSpectrum (𝓞 K))} {q : HeightOneSpectrum (𝓞 K)}

structure Ray (a : K) (S : Set Pl) (χ : Ad →* C2) : Prop where
  fin : S.Finite
  pr : PrincipalAway S
  ker : normRay a S ≤ χ.ker

variable {a : K} {χ : 𝔸ᶠ[K]ˣ →* C2}
namespace Ray
variable (R : Ray a S χ)

def raw (I : Idl) : C2 := χ (ideal_lift R.fin R.pr I).choose

theorem at_lift {I : Idl} {x : Ad} (h : IdealLift S I x) : R.raw I = χ x :=
  IdealLift.same R.ker (ideal_lift R.fin R.pr I).choose_spec h

theorem raw_mul {I J : Idl} (hi : I ≠ 0) (hj : J ≠ 0) :
    R.raw (I*J) = R.raw I * R.raw J := by
  rw [R.at_lift (IdealLift.mul (ideal_lift R.fin R.pr I).choose_spec
    (ideal_lift R.fin R.pr J).choose_spec hi hj),map_mul]
  rfl

theorem raw_one : R.raw 1 = 1 := by
  have h : IdealLift S 1 1 := by
    refine ⟨fun v _ => map_one _,fun v _ => ?_⟩
    simp [exponentAt,FractionalIdeal.count_one]
  rw [R.at_lift h,map_one]

def Away (S : Set Pl) (I : Idl) : Prop :=
  I ≠ 0 ∧ ∀ v ∈ S, exponentAt v I = 0

theorem away_mul (I J : Idl) : Away S (I*J) ↔ Away S I ∧ Away S J := by
  by_cases hi : I = 0
  · simp [hi,Away]
  by_cases hj : J = 0
  · simp [hj,Away]
  have nn (v : Pl) (A : Idl) : 0 ≤ exponentAt v A := FractionalIdeal.count_coe_nonneg K v A
  simp only [Away,mul_ne_zero hi hj,hi,hj,ne_eq,not_false_eq_true,true_and,
    exponent_mul _ hi hj]
  constructor
  · intro h
    exact ⟨fun v hv => by linarith [h v hv,nn v I,nn v J],
      fun v hv => by linarith [h v hv,nn v I,nn v J]⟩
  rintro ⟨f,g⟩ v hv
  rw [f v hv,g v hv,add_zero]

theorem away_prime (out : q ∉ S) : Away S q.asIdeal :=
  ⟨q.ne_bot,fun v hv => FractionalIdeal.count_maximal_coprime K v
    (by rintro rfl; contradiction)⟩

def coeff : Idl →* ℂ where
  toFun I := if Away S I then (TwoLines.weight (R.raw I) : ℂ) else 0
  map_one' := by
    have h : Away S 1 := ⟨one_ne_zero,fun v _ => by simp [exponentAt,FractionalIdeal.count_one]⟩
    rw [ite_eq_left h,R.raw_one,map_one,Int.cast_one]
  map_mul' := by
    intro I J
    rw [away_mul]
    by_cases hi : Away S I
    · by_cases hj : Away S J
      · simp [hi,hj,R.raw_mul hi.1 hj.1]
      simp [hj]
    simp [hi]

theorem coeff_bound (I : Idl) : ‖R.coeff I‖ ≤ 1 := by
  change ‖if Away S I then (TwoLines.weight (R.raw I) : ℂ) else 0‖ ≤ 1
  split
  · by_cases h : R.raw I = 1
    · simp [h]
    simp [TwoLines.weight_neg h]
  simp

theorem coeff_prime (out : q ∉ S) {π : Ad} (h : Uniformizer q π) :
    R.coeff q.asIdeal = (TwoLines.weight (χ π) : ℂ) := by
  change (if Away S q.asIdeal then _ else _) = _
  rw [ite_eq_left (away_prime out),R.at_lift (IdealLift.uniformizer out h)]

end Ray

end
end ACSP.PrimeSeries
