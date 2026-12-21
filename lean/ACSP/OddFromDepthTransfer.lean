import ACSP.QuaternionicWildTraces
import ACSP.HeckeDepthTransfer

/-! # Theorem B with depth preservation at an odd division place

The transfer hypothesis concerns one complex eigenform at a finite
level. At its division place the only local comparison required of
transfer is preservation of positive depth. Galois attachment and
compatibility on wild inertia are separate hypotheses. -/
namespace ACSP.Arithmetic.RamifiedPrime
open NumberField Hermitian Hermitian.QuaternionModel FiniteQuaternions
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D}
    (r : RamifiedPrime B) (norm : B.NormTheorem)

local notation "J" => algebras B norm (ordinary B)


open LocalGroups

theorem level_of_depth_transfer {S : Set (HeckeDataAt r.v)} {e : PadicAlgCl 2 ≃+* ℂ}
    (transfer : depthTransferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (J).points S)
    (good : goodAttachment S e) (localMatch : wildCompatibility S e) :
    r.LevelForms norm := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  exact ⟨e,depthTransferAtLevel.oneLevel (r := r.divisionPlace) (alg := r.completion.algebra)
    r.completion.model r.completion.norm_eq transfer good localMatch⟩

end
end ACSP.Arithmetic.RamifiedPrime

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
theorem odd_from_depth_transfer
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (surface : Picard.WildTraceSurface B.a σ (Units.mk0 a sig.nonzero))
    {dataSet : Set (LocalGroups.HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (transfer : LocalGroups.depthTransferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
        (FiniteQuaternions.ordinary B)).points dataSet)
    (good : LocalGroups.goodAttachment dataSet ι)
    (localMatch : LocalGroups.wildCompatibility dataSet ι)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  have sep := surface.separation sig.2.1 sig.other
  have level := r.level_of_depth_transfer (PositiveNorms.model norms hd σ) transfer good localMatch
  obtain ⟨e,attachment⟩ := RamifiedPrime.ComplexForms.tame r _
    (RamifiedPrime.LevelForms.complex r _ hd level)
  have inv := odd_separated_invariance sig dim hd r (from_affine B _ ambient |>.rank hd)
    (from_affine B _ plane |>.rank hd) sep e attachment (box).level (box).level_compact
  exact (integral_of_rank_invariance sig hd inv).2
    (type_c_metaplectic _ σ hd (from_affine_meta B _ mp))

end
end ACSP.Arithmetic
