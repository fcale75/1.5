import ACSP.OddCoefficients
import ACSP.SpectralH1Surface
import ACSP.DivisionFactorTransfer

/-! # Odd ramification from spectral vanishing in H¹ and local factors

The input at the division place concerns only the local functional
equation and its factors. No depth or fixed-vector assertion is assumed. -/
namespace ACSP.Arithmetic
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
theorem odd_godement_jacquet
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (surface : Picard.SpectralH1Surface B.a σ (Units.mk0 a sig.nonzero))
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    (transfer : normalizedTransfer (r := r.divisionPlace) (Z₁) recD family)
    (factors : matchesDivisionFactors (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment family ι) (localMatch : wildCompatibility family ι) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have h := normalizedTransfer.coefficients (r := r.divisionPlace) (alg := r.completion.algebra)
    (Z₁) r.completion.model recD r.completion.norm_eq transfer factors
  have hs := Picard.SpectralH1Surface.ordinary
    (a := B.a) (σ := σ) (c := Units.mk0 a sig.nonzero) surface
  exact @ACSP.Arithmetic.odd_coefficients F D _ _ _ _ _ B W _ _ _ H σ e a m _ sig dim hd _
    r ambient plane mp hs family ι h good localMatch

end
end ACSP.Arithmetic
