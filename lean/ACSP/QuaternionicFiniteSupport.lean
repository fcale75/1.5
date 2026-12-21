import ACSP.QuaternionicAtTwo
import ACSP.OddFromTransfer
import ACSP.PicardFiniteSupport

/-! # The two quaternionic cases of Theorem B with finite-level surface vanishing -/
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
local notation "C₀" => MonoidHom.ker (Principal.projection
  (IntegralRows.representation B (Fin 3 ⊕ Fin m) (sig.diagonal m)))

variable [IsTotallyReal F]

set_option maxHeartbeats 4200000 in
include dim in
theorem odd_finite_support
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (surface : Picard.FiniteSurfaceSupport B.a σ (Units.mk0 a sig.nonzero))
    {S : Set (LocalGroups.HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (transfer : LocalGroups.transferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
        (FiniteQuaternions.ordinary B)).points S)
    (good : LocalGroups.goodAttachment S ι)
    (localMatch : LocalGroups.wildCompatibility S ι)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  exact odd_from_transfer sig dim hd r ambient plane surface.support transfer good localMatch mp

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_finite_support
    (nonHamilton : ¬ Hamilton F D)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : B.splitAway → Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (surface : Picard.FiniteSurfaceSupport B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (S : Set (LocalGroups.HeckeDataAt r.v)) (ι : PadicAlgCl 2 ≃+* ℂ),
        LocalGroups.transferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
          r.completion.model (Z₁).points S ∧
        LocalGroups.goodAttachment S ι ∧ LocalGroups.wildCompatibility S ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityOneModelComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    exact quaternionic_at_two sig dim hd ambient plane (binary away) surface.support wrong
      (other away v two wrong) mp
  obtain ⟨r,S,ι,transfer,good,localMatch⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  exact odd_finite_support sig dim hd r ambient plane surface transfer good localMatch mp

end
end ACSP.Arithmetic

