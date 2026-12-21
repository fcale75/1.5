import ACSP.TraceIntegralCombination

/-! # Integral coefficients can be detected in the product of completions above p -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]
    (v w : OddPlace F)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => FieldAt v
local notation "Kᵥ'" => FieldAt w
local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "σᵥ'" => algebraMap F (FieldAt w)
namespace OddPlace

variable {p : ℕ} [hp : Fact p.Prime]


structure IntegerBasis (b : Basis J ℚ F) : Prop where
  integral : ∀ i, b i ∈ (algebraMap (𝓞 F) F).range
  coordinates : ∀ a : 𝓞 F, ∀ i, ∃ z : ℤ, b.coord i (algebraMap (𝓞 F) F a) = (z : ℚ)

theorem number_basis (F : Type) [Field F] [NumberField F] :
    IntegerBasis (integralBasis F) where
  integral i := ⟨RingOfIntegers.basis F i,(integralBasis_apply F i).symm⟩
  coordinates a i := ⟨(RingOfIntegers.basis F).repr a i,by
    rw [Basis.coord_apply,integralBasis_repr_apply]; simp⟩

variable {b : Basis J ℚ F} (U : IntegerBasis b)

include U in
omit [Fintype J] [DecidableEq J] in
theorem IntegerBasis.stable : CurvePlane.StableBasis b := by
  intro a
  choose u hu using U.integral
  choose z hz using U.coordinates
  refine ⟨fun i j => z (u j * a) i,fun i j => ?_⟩
  rw [← hz,map_mul,hu]

include U in
theorem IntegerBasis.rational (a : J → ℕ) (n : ℕ)
    (h : (∑ j, b j * (a j : F)) / (p : F)^n ∈ (algebraMap (𝓞 F) F).range) (i : J) :
    (a i : ℚ_[p]) / p^n ∈ PadicInt.subring p := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz⟩ := U.coordinates y i
  have eq : algebraMap (𝓞 F) F y = ∑ j, ((a j : ℚ) / (p : ℚ)^n) • b j := by
    rw [hy,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def,map_div₀,map_pow,map_natCast,map_natCast,mul_comm,div_mul_eq_mul_div]
  rw [eq,map_sum,Finset.sum_eq_single i] at hz
  · rw [map_smul,Basis.coord_apply,Basis.repr_self_apply,ite_eq_left rfl,smul_eq_mul,mul_one] at hz
    have h' := congrArg (algebraMap ℚ ℚ_[p]) hz
    rw [map_div₀,map_natCast,map_pow,map_natCast,map_intCast] at h'
    rw [h']
    exact intCast_mem _ _
  · intro j _ hne
    rw [map_smul,Basis.coord_apply,Basis.repr_self_apply,ite_eq_right hne,smul_zero]
  · simp

include U in
theorem IntegerBasis.detect (odd : Odd p) (x : J → ℚ_[p]) (h : IntegralCombination b x) :
    ∀ i, x i ∈ PadicInt.subring p := by
  choose u hu using U.integral
  obtain ⟨n,a,ha⟩ := rational_parts x
  have e := integral_quotient odd u (fun j => (hu j).symm) x h n a ha
  simp only [map_sum,map_mul,map_natCast,hu] at e
  intro i
  simpa only [sub_add_cancel] using (PadicInt.subring p).add_mem (ha i) (U.rational a n e i)

end OddPlace

end
end ACSP.Arithmetic.HamiltonSplit

