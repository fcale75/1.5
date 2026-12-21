import ACSP.DivisionZetaEquation
import ACSP.TameHaarCoefficient

/-! # The odd ramified prime from a single local integral identity -/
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


variable {a m : ℕ} [IsUltrametricDist D] [ProperSpace D]

theorem HaarCoefficient.of_integrals (norm : ∀ x, ‖x‖ = C.absolute x)
    {W : Submodule ℂ (L.H → ℂ)} (c : ComplexConstituent Γ W)
    {f : L.H → ℂ} (hf : f ∈ W) {y : L.H} (ne : f y ≠ 0)
    {b : D → ℂ} (eval : ∀ u : Dˣ, b u.val = f (y * r.factor.incl u))
    (fe : let _ : MeasurableSpace D := borel D
          ∃ μ : Measure D, μ.IsAddHaarMeasure ∧ integralEquation C μ b a m) :
    HaarCoefficient (r := r) C W a m := by
  let _ : MeasurableSpace D := borel D
  let _ : BorelSpace D := ⟨rfl⟩
  obtain ⟨μ,haar,eq⟩ := fe
  have lc : IsLocallyConstant (fun u : Dˣ => b u.val) := by
    rw [show (fun u : Dˣ => b u.val) = fun u => f (y * r.factor.incl u) from funext eval]
    exact ((c.smooth f hf).comp_continuous r.inc).comp (fun g => g y)
  exact ⟨μ,haar,f,hf,y,b,ne,eval,eq.expand C μ norm lc⟩

end
end ACSP.LocalGroups
