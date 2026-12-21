import ACSP.OddFiniteAdelic

/-! # The common surface and conductor arguments for quaternionic planes -/
namespace ACSP.Picard
open NumberField
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)] {σ : F →+* ℝ} {c : Fˣ}
    {centres : PELSpectrum F}

theorem PELFiniteSurface.separation (h : PELFiniteSurface a σ c centres)
    (neg : σ c.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val) :
    FixedSeparation a c := by
  have h' : PELAdelicSurface a σ c Sim.Away.Quadratic.naturalAdelicBase
      Sim.Away.Quadratic.naturalAdelicBase_inducing centres := h
  exact h'.spectral.correspondence.principal.separation neg other

end
end ACSP.Picard

namespace ACSP.Arithmetic
open scoped Picard.Sim.Away.Quadratic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

open Module

open LocalGroups
variable (r : RamifiedPrime B) (law : B.NormTheorem)
local notation "Z₁" => FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)

def OddTransfer : Prop :=
  ∃ (family : Set (HeckeDataAt r.v)) (ι : PadicAlgCl 2 ≃+* ℂ)
    (recD : DivisionCorrespondence r.v r.completion.Carrier),
    normalizedTransfer (r := r.divisionPlace) (Z₁) recD family ∧
    divisionConductorBound (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD ∧
    goodAttachment family ι ∧
    ∀ h ∈ family, h.swanBound ι

set_option maxHeartbeats 3200000 in
theorem OddTransfer.level (hd : B.definite) (input : OddTransfer r law) : r.LevelForms law := by
  obtain ⟨family,ι,recD,transfer,bound,good,comparison⟩ := input
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  refine ⟨ι,?_⟩
  apply factorTransfer.level_of_tame_test (r := r.divisionPlace) (alg := r.completion.algebra)
    (Z₁) r.completion.model recD hd law (PlaneCoordinates.norm_of_line r.model (Z₁))
    r.prime_odd r.ramified.decay (normalizedTransfer.factors (r := r.divisionPlace) (Z₁) _ transfer)
    good
  intro E _ _ _ τ sm ir large h hs rel ρ atGood tame
  obtain ⟨fac,std,fe,le⟩ := bound τ sm ir large _ rel
  have gt := DivisionFactors.conductor_gt_two (r := r.divisionPlace)
    (alg := r.completion.algebra) r.completion.model r.completion.norm_eq sm ir large std fe
  have ht := atGood.conductor_le_two r.prime r.prime_odd r.over (comparison h hs) tame
  exact (gt.not_ge (le.trans ht)).elim

end
end ACSP.Arithmetic

