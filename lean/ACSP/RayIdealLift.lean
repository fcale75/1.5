import ACSP.NormInertPrimes
import ACSP.ArchimedeanCutoff
import ACSP.IndependentSigns

/-! # Lifting ideals to ideles with components one on a finite set -/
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

open FractionalIdeal

def exponentAt (v : Pl) (I : Idl) := count K v (I : FractionalIdeal (𝓞 K)⁰ K)

theorem exponent_mul (v : Pl) {I J : Idl} (hi : I ≠ 0) (hj : J ≠ 0) :
    exponentAt v (I*J) = exponentAt v I + exponentAt v J := by
  unfold exponentAt
  rw [coeIdeal_mul,count_mul K v (coeIdeal_ne_zero.mpr hi) (coeIdeal_ne_zero.mpr hj)]

theorem exponent_span (v : Pl) {x : 𝓞 K} (nz : x ≠ 0) :
    exponentAt v (Ideal.span {x}) = -ord v (Units.mk0 (x : K) (by simpa using nz)) := by
  unfold exponentAt ord
  rw [← principal_count,coe_toPrincipalIdeal,coeIdeal_span_singleton]
  rfl

def IdealLift (S : Set Pl) (I : Idl) (z : Ad) : Prop :=
  (∀ v ∈ S, component v z = 1) ∧ ∀ v ∉ S, (val v z).toAdd = -exponentAt v I

theorem ideal_lift (fin : S.Finite) (pr : PrincipalAway S) (I : Idl) :
    ∃ z, IdealLift S I z := by
  have h : ∀ᶠ v in cofinite, -exponentAt v I = 0 := by
    filter_upwards [finite_factors (I : FractionalIdeal (𝓞 K)⁰ K)] with v hv
    exact neg_eq_zero.mpr hv
  obtain ⟨a,ha⟩ := pr _ h
  let x := (data K).δ a
  let y := prescribe fin.toFinset (fun v => component v x)
  refine ⟨x/y,fun v hv => ?_,fun v hv => ?_⟩
  · have e : component v y = component v x :=
      prescribe_inside _ _ _ (fin.mem_toFinset.mpr hv)
    rw [map_div,e,div_self']
  have e : val v y = 1 := prescribe_outside _ _ _ (mt fin.mem_toFinset.mp hv)
  rw [map_div,e,_root_.div_one,show val v x = v.valuationOfNeZero a from agrees v a]
  exact ha v hv

variable {I J : Ideal (𝓞 K)} {x y : 𝔸ᶠ[K]ˣ}
theorem IdealLift.mul (a : IdealLift S I x) (b : IdealLift S J y)
    (hi : I ≠ 0) (hj : J ≠ 0) : IdealLift S (I*J) (x*y) := by
  refine ⟨fun v hv => by rw [map_mul,a.1 v hv,b.1 v hv,one_mul],fun v hv => ?_⟩
  rw [map_mul,toAdd_mul,a.2 v hv,b.2 v hv,exponent_mul v hi hj,neg_add]

theorem IdealLift.uniformizer (out : q ∉ S) (h : Uniformizer q x) :
    IdealLift S q.asIdeal x := by
  refine ⟨fun v hv => Units.ext (h.1 v (by rintro rfl; contradiction)),fun v _ => ?_⟩
  unfold exponentAt
  rw [count_maximal]
  by_cases e : q = v
  · subst v
    simp [h.value]
  simp [e,h.1.outside v (Ne.symm e)]

theorem IdealLift.same {a : K} {χ : Ad →* C2} (ker : normRay a S ≤ χ.ker)
    (b : IdealLift S I x) (c : IdealLift S I y) : χ x = χ y := by
  rw [← div_eq_one,← map_div]
  apply MonoidHom.mem_ker.mp
  apply ker
  apply (le_sup_right : normLevel a S ≤ normRay a S)
  refine ⟨fun v hv => ?_,fun v hv => ?_⟩
  · rw [map_div,b.1 v hv,c.1 v hv,_root_.div_one]
    exact Subgroup.one_mem _
  rw [map_div,div_eq_one]
  exact Multiplicative.toAdd.injective ((b.2 v hv).trans (c.2 v hv).symm)

end
end ACSP.PrimeSeries
