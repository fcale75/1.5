import ACSP.FiniteAdelicBaseChange

/-! # Theorem B with odd ramification and canonical adelic coefficients

The isomorphism of the finite adelic rings is proved over any number field.
The complex and spectral hypotheses now use the canonical map. -/
namespace ACSP.Picard
open NumberField Sim.Away.Quadratic

def PELFiniteSurface {F : Type} [Field F] [NumberField F] (a : F)
    [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ) (c : Fˣ) (centres : PELSpectrum F) : Prop :=
  PELAdelicSurface a σ c naturalAdelicBase naturalAdelicBase_inducing centres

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

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical

open LocalGroups
local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)
variable [IsTotallyReal F]

set_option maxHeartbeats 4700000 in
include dim in
theorem odd_finite_adelic
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (centres : Picard.PELSpectrum F)
    (surface : Picard.PELFiniteSurface B.a σ (Units.mk0 a sig.nonzero) centres)
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    (transfer : normalizedTransfer (r := r.divisionPlace) (Z₁) recD family)
    (bound : divisionConductorBound (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment family ι)
    (comparison : ∀ h ∈ family, h.swanBound ι) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  exact odd_pel_adelic (B := B) (m := m) (family := family) (ι := ι) sig dim hd r
    ambient plane mp Picard.Sim.Away.Quadratic.naturalAdelicBase
    Picard.Sim.Away.Quadratic.naturalAdelicBase_inducing centres surface recD transfer bound good comparison

end
end ACSP.Arithmetic

