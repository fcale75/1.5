import ACSP.ResidualHeckeCriterion
import ACSP.QuaternionicIntegralModels

/-! # Theorem B at an odd division place using residual local compatibility -/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain OddDivision
variable {F k : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    {v : HeightOneSpectrum (𝓞 F)} {S : Set (HeckeDataAt v)} {e : PadicAlgCl 2 ≃+* ℂ}

theorem goodAttachment.wild_iff (h : goodAttachment S e)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) (π : order (PadicAlgCl 2) →+* k) :
    wildCompatibility S e ↔ ∀ f ∈ S, f.residualMatch e π := by
  have eq (f : HeckeDataAt v) (mem : f ∈ S) : f.atWild e ↔ f.residualMatch e π :=
    (h f mem).choose_spec.wild_iff odd π
  exact ⟨fun a f hf => (eq f hf).mp (a f hf),fun a f hf => (eq f hf).mpr (a f hf)⟩

end ACSP.LocalGroups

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

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical
local notation "d₀" => sig.diagonal m
local notation "C₀" => MonoidHom.ker (Principal.projection
  (IntegralRows.representation B (Fin 3 ⊕ Fin m) (sig.diagonal m)))
local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)

variable [IsTotallyReal F]

set_option maxHeartbeats 4200000 in
include dim in
theorem odd_integral_models_residual
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (surface : Picard.WildTraceSurface B.a σ (Units.mk0 a sig.nonzero))
    {dataSet : Set (LocalGroups.HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (transfer : LocalGroups.depthTransferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
        (FiniteQuaternions.ordinary B)).points dataSet)
    (good : LocalGroups.goodAttachment dataSet ι)
    {k : Type} [Field k] [CharP k 2] (π : order (PadicAlgCl 2) →+* k)
    (localMatch : ∀ f ∈ dataSet, f.residualMatch ι π)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  exact odd_integral_models sig dim hd r ambient plane surface transfer good
    ((good.wild_iff r.odd π).mpr localMatch) mp

end
end ACSP.Arithmetic
