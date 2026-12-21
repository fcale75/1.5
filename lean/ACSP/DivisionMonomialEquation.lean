import ACSP.DivisionZetaExpansion

/-! # The local functional equation without any Euler factor comparison -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


open ClassSet.Neighbor

open LocalInertia

open MeasureTheory
variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)


variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {τ : Dˣ →* E ≃ₗ[ℂ] E}
    [ProperSpace D] [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x)
    (sm : Smooth τ) (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (large : 2 < Module.finrank ℂ E)
local notation "qv" => r.v.asIdeal.absNorm
local notation "rootq" => (Real.sqrt r.v.asIdeal.absNorm : ℂ)

/-- The factors on the representation side are defined by the least common
denominators of the direct and contragredient zeta integrals. -/
def DivisionFactors.standard (τ : Dˣ →* E ≃ₗ[ℂ] E) (fac : DivisionFactors) : Prop :=
  let _ : MeasurableSpace Dˣ := borel Dˣ
  ∃ ν : Measure Dˣ, ν.IsHaarMeasure ∧
    eulerDenominator C ν τ false fac.direct ∧ eulerDenominator C ν τ true fac.dual

include norm sm irr large in
theorem DivisionFactors.trivial {fac : DivisionFactors}
    (h : fac.standard (r := r) C τ) : fac.direct = 1 ∧ fac.dual = 1 := by
  let _ : MeasurableSpace Dˣ := borel Dˣ
  let _ : BorelSpace Dˣ := ⟨rfl⟩
  obtain ⟨ν,haar,p,q⟩ := h
  exact ⟨(eulerDenominator_iff C norm sm irr large ν false _).mp p,
    (eulerDenominator_iff C norm sm irr large ν true _).mp q⟩

include norm sm irr large in
theorem DivisionFactors.monomial {fac : DivisionFactors}
    (h : fac.standard (r := r) C τ) (fe : fac.functionalEquation (r := r) C τ)
    (x : E) (p : E →ₗ[ℂ] ℂ) (b : D → ℂ) (hb : ∀ u : Dˣ, b u.val = p (τ u x)) :
    let _ : MeasurableSpace D := borel D
    ∃ μ : Measure D, μ.IsAddHaarMeasure ∧ integralEquation C μ b fac.conductor (2 - fac.conductor) := by
  let _ : MeasurableSpace D := borel D
  let _ : BorelSpace D := ⟨rfl⟩
  let _ : MeasurableSpace Dˣ := borel Dˣ
  let _ : BorelSpace Dˣ := ⟨rfl⟩
  obtain ⟨hp,hq⟩ := DivisionFactors.trivial (r := r) C norm sm irr large h
  obtain ⟨ψ,prim⟩ := primitive_local (v := r.v) (k := ℂ)
  obtain ⟨μ,ν,ε,haar,mult,ne,eq⟩ := fe ψ prim
  have nt := primitive_trace_nonzero C ψ prim
  have nn : rootq ≠ 0 := by
    have nz : (qv : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp r.v.ne_bot)
    rw [← sqrt_card_square (v := r.v)] at nz
    exact fun h => nz (by rw [h]; norm_num)
  refine ⟨μ,haar,ψ,1,1,ε * rootq^fac.conductor,prim.1,nt,by simp,by simp,
    mul_ne_zero ne (pow_ne_zero _ nn),?_⟩
  intro f test
  apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
  intro X hx
  have nz : X ≠ 0 := hx
  refine ⟨nz,?_⟩
  have e := eq x p b hb f (principalTest.regular μ test)
    (regular_fourier C μ norm prim.1 nt test) X nz
  let ν' := normalizedZetaMeasure C μ
  have : ν'.IsHaarMeasure := multiplicative_haar C norm μ
  have meas : zetaNormalization C μ ν' := zeta_normalized C μ norm
  simp only [hp,hq,Polynomial.eval_one,one_mul,mul_one] at e
  rw [← gj_dual C μ norm ν' meas,← gj_direct C μ norm ν' meas,
    gjIntegral_scale C ν ν',gjIntegral_scale C ν ν' f b X,
    Polynomial.eval_one,one_mul,Polynomial.eval_one,mul_one,e,mul_pow]
  simp only [NNReal.smul_def,Complex.real_smul]
  ring

end
end ACSP.LocalGroups
