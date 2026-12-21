import ACSP.HeckeSwanBound
import ACSP.OddCoefficients
import ACSP.SpectralH1Surface
import ACSP.DivisionConductorLower

/-! # Theorem B at odd ramification with only a conductor inequality at the division prime

The Euler polynomials on the representation side are computed in Lean.
No comparison of Euler polynomials with the parameter is required here. -/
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
theorem odd_separated_conductor
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (sep : Picard.FixedSeparation B.a (Units.mk0 a sig.nonzero))
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    (transfer : normalizedTransfer (r := r.divisionPlace) (Z₁) recD family)
    (bound : divisionConductorBound (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment family ι)
    (test : ∀ h ∈ family, ∀ ρ, h.atGood ι ρ →
      (QuadraticForms.quadraticReciprocity F).wild r.v ≤ ρ.ker → h.localData.conductor ≤ 2) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  let law := PositiveNorms.model norms hd σ
  have level : r.LevelForms law := by
    refine ⟨ι,?_⟩
    apply factorTransfer.level_of_tame_test (r := r.divisionPlace) (alg := r.completion.algebra)
      (Z₁) r.completion.model recD hd law (PlaneCoordinates.norm_of_line r.model (Z₁))
      r.prime_odd r.ramified.decay (normalizedTransfer.factors (r := r.divisionPlace) (Z₁) _ transfer)
      good
    intro E _ _ _ τ sm ir large h hs rel ρ atGood tame
    obtain ⟨fac,std,fe,le⟩ := bound τ sm ir large _ rel
    have gt := DivisionFactors.conductor_gt_two (r := r.divisionPlace)
      (alg := r.completion.algebra) r.completion.model r.completion.norm_eq sm ir large std fe
    exact (gt.not_ge (le.trans (test h hs ρ atGood tame))).elim
  have orderTwo : Affine.metaplectic (sig.diagonal m) B.a B.b :=
    (Affine.metaplectic_iff_order (I := Fin 3 ⊕ Fin m) (sig.diagonal m) B.a B.b).mpr mp
  apply (Principal.model_order_two_iff _).mpr
  obtain ⟨e,attachment⟩ := RamifiedPrime.ComplexForms.tame r _
    (RamifiedPrime.LevelForms.complex r _ hd level)
  have inv := odd_separated_invariance sig dim hd r (from_affine B _ ambient |>.rank hd)
    (from_affine B _ plane |>.rank hd) sep e attachment (box).level (box).level_compact
  exact ((integral_of_rank_invariance sig hd inv).2
    (type_c_metaplectic _ σ hd (from_affine_meta B _ orderTwo))).1

set_option maxHeartbeats 4700000 in
include dim in
theorem odd_conductor_test
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (surface : Picard.SpectralH1Surface B.a σ (Units.mk0 a sig.nonzero))
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    (transfer : normalizedTransfer (r := r.divisionPlace) (Z₁) recD family)
    (bound : divisionConductorBound (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment family ι)
    (test : ∀ h ∈ family, ∀ ρ, h.atGood ι ρ →
      (QuadraticForms.quadraticReciprocity F).wild r.v ≤ ρ.ker → h.localData.conductor ≤ 2) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  have hs := Picard.SpectralH1Surface.ordinary
    (a := B.a) (σ := σ) (c := Units.mk0 a sig.nonzero) surface
  have surf : Picard.HeckeIdealSurface B.a σ (Units.mk0 a sig.nonzero) :=
    Picard.OrdinarySurface.hecke (a := B.a) (σ := σ) (c := Units.mk0 a sig.nonzero) hs
  have sep := surf.separation sig.2.1 sig.other
  apply odd_separated_conductor (B := B) (m := m) (family := family) (ι := ι)
    sig dim hd r ambient plane mp sep recD transfer bound good
  exact test

set_option maxHeartbeats 4700000 in
include dim in
theorem odd_conductor_bound
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (surface : Picard.SpectralH1Surface B.a σ (Units.mk0 a sig.nonzero))
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    (transfer : normalizedTransfer (r := r.divisionPlace) (Z₁) recD family)
    (bound : divisionConductorBound (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment family ι) (localMatch : wildCompatibility family ι) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  apply odd_conductor_test sig dim hd r ambient plane mp surface recD transfer bound good
  intro h hs ρ atGood tame
  rw [h.localData.tame (atGood.tame (localMatch h hs) tame)]
  exact Nat.sub_le _ _

set_option maxHeartbeats 4700000 in
include dim in
theorem odd_swan_bound
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (surface : Picard.SpectralH1Surface B.a σ (Units.mk0 a sig.nonzero))
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    (transfer : normalizedTransfer (r := r.divisionPlace) (Z₁) recD family)
    (bound : divisionConductorBound (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment family ι)
    (comparison : ∀ h ∈ family, h.swanBound ι) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  apply odd_conductor_test sig dim hd r ambient plane mp surface recD transfer bound good
  intro h hs ρ atGood tame
  exact atGood.conductor_le_two r.prime r.prime_odd r.over (comparison h hs) tame

end
end ACSP.Arithmetic
