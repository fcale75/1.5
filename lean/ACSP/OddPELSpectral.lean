import ACSP.SpectralComplexLevels

/-! # Theorem B at odd ramification with a separate local spectral input

Fix the split centres independently of levels and of the Hermitian form.
On the geometric side use the PEL group away from t and the split factor
at t, with vanishing at the spectral character in degree one. -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Geometric
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
open Local NegativeLines
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "D" => QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0
local notation "U" => GL (Fin 3) (T)
variable (c : AdelicBase F) (d : Fin 3 → Fˣ)
variable (v : HeightOneSpectrum (𝓞 F))
local notation "i" => algebraMap F (v.adicCompletion F)
variable (t : ℕ)
local notation "H" => diagonalForm a d

open Ball DoubleCosets Topology
attribute [local instance] hausdorff disconnected_space
variable (hc : IsInducing c.equiv)

variable [Fact t.Prime] {I k : Type} [Fintype I] [Field k]

def pelSpectral (hc : IsInducing c.equiv)
    (C : ParabolicCenter t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU (H))) : Prop :=
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  spectralAtComplex C (pelDiagonal c d t a)
    ((atSplit τ (fun _ => 1)).comp (GU (H)).subtype) Y.D

set_option maxHeartbeats 2800000 in
theorem pelSpectral.correspondence (C : ParabolicCenter t I k)
    (τ : I → E →+* ℚ_[t]) (Y : Domain (GU (H))) [ContractibleSpace Y.D]
    (tk : (t:k) ≠ 0) (van : pelSpectral c d t hc C τ Y) :
    correspondenceAtLevels t (H) tk (fun j => PrincipalLevelSpectrum.of_parabolic j C) τ Y := by
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  let _ : IsTopologicalGroup (awayGroup t (H)) :=
    (awayEquiv t (H)).toHomeomorph.isInducing.isTopologicalGroup (awayEquiv t (H))
  exact spectralAtComplex.levels C tk
    (spectralAtComplex.changeAway (pelAwayHomeo c d t hc)
      (pelAwayHomeo_diag c d t hc (a := a)) C van)

end
end ACSP.Picard.Sim.Away.Quadratic

namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E

open Sim.PEL

open Sim.Away.Quadratic Topology

def PELSpectrum (F : Type) [Field F] [NumberField F] :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ) [Fact t.Prime], 3 < t → ℓ ≠ t →
    Sim.ParabolicCenter t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ))

def PELSpectralSurface (c : Fˣ) (β : AdelicBase F) (hb : IsInducing β.equiv)
    (centres : PELSpectrum F) : Prop :=
  let d : Fin 3 → Fˣ := ![c,1,1]
  (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
    σ (d 0).val < 0 → (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    Polarized (diagonalForm a d) →
    Sim.Geometric.PELFunctor a d →
    Sim.Geometric.ReducedSimple a d →
    Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
    ∀ L : RealStructures a d, HodgeConditions d L →
    Module.finrank ℂ (positiveTangent d L) = 2 →
    ∀ Y : Sim.Domain (Sim.GU (diagonalForm a d)), RealizesClass d L Y →
    ∀ [ContractibleSpace Y.D],
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → ∀ large : 3 < t, ∀ ne : ℓ ≠ t, ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    pelSpectral β d t hb (centres ℓ t large ne) τ Y

variable {a σ} {c : Fˣ} {β : AdelicBase F} {hb : IsInducing β.equiv} {centres : PELSpectrum F}

set_option maxHeartbeats 2600000 in
omit [IsTotallyReal F] in
theorem PELSpectralSurface.correspondence (h : PELSpectralSurface a σ c β hb centres) :
    CorrespondenceSurface a σ c := by
  intro ha cm neg pos other pol pel red simple L hod dim Y hY ctr ℓ hl
  obtain ⟨b,van⟩ := h ha cm neg pos other pol pel red simple L hod dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split dual model
  exact ⟨_,pelSpectral.correspondence β _ t hb (centres ℓ t large ne) τ Y
    (distinct_coefficients ne) (van t gt large ne st τ ex cov split dual model)⟩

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
theorem odd_pel_spectral
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (β : Picard.Sim.Away.Quadratic.AdelicBase F) (hb : IsInducing β.equiv)
    (centres : Picard.PELSpectrum F)
    (surface : Picard.PELSpectralSurface B.a σ (Units.mk0 a sig.nonzero) β hb centres)
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    (transfer : normalizedTransfer (r := r.divisionPlace) (Z₁) recD family)
    (bound : divisionConductorBound (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment family ι)
    (comparison : ∀ h ∈ family, h.swanBound ι) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  exact odd_correspondence (B := B) (m := m) (family := family) (ι := ι) sig dim hd r
    ambient plane mp surface.correspondence recD transfer bound good comparison

end
end ACSP.Arithmetic

