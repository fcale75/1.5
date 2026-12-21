import ACSP.HeckeResidualBreak
import ACSP.ResidualFormDepth
import ACSP.OddResidualModels

/-! # Theorem B at an odd division place via the residual upper break -/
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


variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)



open LocalInertia
variable {k : Type} [Field k] [CharP k 2]


theorem depthTransferAtLevel.residualDepth
    {P : Points B N} {e : K₂ ≃+* ℂ} {π : order (PadicAlgCl 2) →+* k}
    {S : Set (HeckeDataAt r.v)} (odd : (2 : 𝓞 F) ∉ r.v.asIdeal)
    (transfer : depthTransferAtLevel (r := r) C P S)
    (good : goodAttachment S e) (localMatch : ∀ h ∈ S, h.residualMatch e π) :
    ResidualDepthAtLevel (r := r) C P e π := by
  intro U cp fin f nf fix W c full χ sm fc rat sc moved a eigen
  obtain ⟨h,mem,localData,values⟩ := transfer U cp fin f nf fix c full χ sm fc rat sc moved a eigen
  obtain ⟨ρ,atGood⟩ := good h mem
  refine ⟨ρ,atGood.1,?_,fun d pos depth =>
    (localMatch h mem).upper_break atGood odd (localData d pos depth)⟩
  intro q
  obtain ⟨ok,tr,cent⟩ := values q
  obtain ⟨trace,det⟩ := atGood.values ok
  exact ⟨(atGood.2 _ ok).1,trace.trans tr,by rw [det,cent]⟩

end
end ACSP.LocalGroups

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

theorem level_of_residual_depth {k : Type} [Field k] [CharP k 2]
    {e : PadicAlgCl 2 ≃+* ℂ} {π : OddDivision.order (PadicAlgCl 2) →+* k}
    (forms : ResidualDepthAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (J).points e π) : r.LevelForms norm := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  exact ⟨e,ResidualDepthAtLevel.oneLevel (r := r.divisionPlace) (alg := r.completion.algebra)
    r.completion.model r.completion.norm_eq r.odd forms⟩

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
theorem odd_integral_models_break
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (surface : Picard.WildTraceSurface B.a σ (Units.mk0 a sig.nonzero))
    {k : Type} [Field k] [CharP k 2] {ι : PadicAlgCl 2 ≃+* ℂ}
    {π : order (PadicAlgCl 2) →+* k}
    (forms : LocalGroups.ResidualDepthAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (Z₁).points ι π)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  have sep := surface.separation sig.2.1 sig.other
  have level := r.level_of_residual_depth (PositiveNorms.model norms hd σ) forms
  apply (Principal.model_order_two_iff _).mpr
  obtain ⟨e,attachment⟩ := RamifiedPrime.ComplexForms.tame r _
    (RamifiedPrime.LevelForms.complex r _ hd level)
  have inv := odd_separated_invariance sig dim hd r (from_affine B _ ambient |>.rank hd)
    (from_affine B _ plane |>.rank hd) sep e attachment (box).level (box).level_compact
  exact ((integral_of_rank_invariance sig hd inv).2
    (type_c_metaplectic _ σ hd (from_affine_meta B _ mp))).1

end
end ACSP.Arithmetic
