import ACSP.ParameterIntegralEquation
import ACSP.TameTraceTransfer

/-! # The local parameter and the action of principal units -/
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


open MeasureTheory
variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)



open LocalInertia

/-- The integral identity for coefficients of a single eigenform.
The coefficient at zero can be assigned any value. -/
def parameterOf (f : L.H → ℂ) (T : InertialData (r.v.adicCompletion F)) : Prop :=
  let _ : MeasurableSpace D := borel D
  ∀ y, f y ≠ 0 → ∃ (b : D → ℂ) (μ : Measure D), μ.IsAddHaarMeasure ∧
    (∀ u : Dˣ, b u.val = f (y * r.factor.incl u)) ∧ parameterEquation C μ b T

variable [IsUltrametricDist D] [ProperSpace D]

theorem parameterOf.fixed (norm : ∀ x, ‖x‖ = C.absolute x)
    {f : L.H → ℂ} (nf : f ≠ 0)
    (c : ComplexConstituent Γ (cyclic (regular L.H ℂ) f))
    {T : InertialData (r.v.adicCompletion F)}
    (h : parameterOf (r := r) C f T)
    (tr : ∀ w, (T.wildAction w).val.trace = 2) :
    ∃ z ∈ cyclic (regular L.H ℂ) f, z ≠ 0 ∧ ∀ d ∈ principalUnits D, ∀ y, z (y*r.factor.incl d) = z y := by
  let _ : MeasurableSpace D := borel D
  obtain ⟨y,ny⟩ := Function.ne_iff.mp nf
  obtain ⟨b,μ,haar,eval,eq⟩ := h y ny
  have coeff : HaarCoefficient (r := r) C (cyclic (regular L.H ℂ) f) T.conductor T.dim :=
    HaarCoefficient.of_integrals C norm c (generator (regular L.H ℂ) f).property ny eval
      ⟨μ,haar,eq.integrals C μ⟩
  exact coeff.invariant C norm c T.dim_le (T.tame tr)

end
end ACSP.LocalGroups
