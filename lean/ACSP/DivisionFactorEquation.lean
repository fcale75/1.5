import ACSP.DivisionGodementJacquet
import ACSP.DivisionZetaUniqueness
import ACSP.DivisionTestCoefficient

/-! # Isolating the local functional equation and the comparison of factors

The functional equation belongs to the representation of the division group.
The second input identifies its Euler factors and conductor with the local
parameter. The central epsilon constant is never compared. -/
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


structure DivisionFactors where
  direct : Polynomial ℂ
  dual : Polynomial ℂ
  conductor : ℕ

variable {E : Type} [AddCommGroup E] [Module ℂ E] (τ : Dˣ →* E ≃ₗ[ℂ] E)

def DivisionFactors.matchesParameter (fac : DivisionFactors)
    (T : InertialData (r.v.adicCompletion F)) : Prop :=
  LocalFactors.realizes T fac.direct fac.dual ∧ fac.conductor = T.conductor

def DivisionFactors.functionalEquation (fac : DivisionFactors) : Prop :=
  let _ : MeasurableSpace D := borel D
  let _ : MeasurableSpace Dˣ := borel Dˣ
  ∀ ψ : r.v.adicCompletion F →+ Additive ℂˣ, PrimitiveLocal (v := r.v) ψ →
    ∃ (μ : Measure D) (ν : Measure Dˣ) (ε : ℂ),
    μ.IsAddHaarMeasure ∧ ν.IsHaarMeasure ∧ ε ≠ 0 ∧
    ∀ (x : E) (p : E →ₗ[ℂ] ℂ) (b : D → ℂ), (∀ u : Dˣ, b u.val = p (τ u x)) →
    ∀ f : D → ℂ, regularTest f → regularTest (traceFourier C μ ψ f) →
    ∀ X : ℂ, X ≠ 0 →
      let Y := (r.v.asIdeal.absNorm : ℂ)⁻¹ * X⁻¹
      fac.dual.eval Y * gjIntegral C ν (traceFourier C μ ψ f) (fun y => b y⁻¹) Y =
        ε * ((Real.sqrt r.v.asIdeal.absNorm : ℂ) * X)^fac.conductor *
          fac.direct.eval X * gjIntegral C ν f b X

theorem DivisionFactors.coefficient [ProperSpace D] [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x) [Nontrivial E]
    {fac : DivisionFactors} {T : InertialData (r.v.adicCompletion F)}
    (law : fac.functionalEquation (r := r) C τ) (matchT : fac.matchesParameter (r := r) T) :
    (coefficientCorrespondence (r := r) C).corresponds τ T := by
  let _ : MeasurableSpace D := borel D
  let _ : BorelSpace D := ⟨rfl⟩
  let _ : MeasurableSpace Dˣ := borel Dˣ
  let _ : BorelSpace Dˣ := ⟨rfl⟩
  obtain ⟨ψ,prim⟩ := primitive_local (v := r.v) (k := ℂ)
  obtain ⟨μ,ν,ε,haar,mult,ne,h⟩ := law ψ prim
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  classical
  let b := fun u : D => if h : u ≠ 0 then p (τ (Units.mk0 u h) x) else 0
  have hb (u : Dˣ) : b u.val = p (τ u x) := by simp [b,u.ne_zero]
  refine ⟨x,p,by rw [hp]; exact one_ne_zero,b,μ,haar,hb,?_⟩
  apply gjEquation.parameter C μ norm (normalizedZetaMeasure C μ) ψ
    (zeta_normalized C μ norm) prim
  have := multiplicative_haar C norm μ
  apply gjEquation.changeHaar C μ ν
  refine ⟨fac.direct,fac.dual,ε,matchT.1,ne,?_⟩
  rw [← matchT.2]
  exact h x p b hb

end
end ACSP.LocalGroups
