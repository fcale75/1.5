import ACSP.PELProductSpectral

/-! # Theorem B at odd ramification with complex levels of the PEL group

Both factors are in the original PEL coordinates. Lean obtains the split
coordinates, their topology and the principal tower from one global lattice. -/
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
open scoped Sim.Geometric

open Sim.Away.Quadratic Topology

def PELProductSurface (c : Fˣ) (β : AdelicBase F) (hb : IsInducing β.equiv)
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
    Sim.Covers τ →
    ∀ (φ : Sim.Geometric.groupOver ℚ_[t] a d ≃ₜ* Sim.GroupAt ℚ_[t] (F →ₐ[ℚ] ℚ_[t]))
      (hφ : Sim.Geometric.IntegralSplitting d st τ φ),
    pelProductSpectral β d t hb (centres ℓ t large ne) st τ Y φ hφ

variable {a σ} {c : Fˣ} {β : AdelicBase F} {hb : IsInducing β.equiv} {centres : PELSpectrum F}

set_option maxHeartbeats 2600000 in
omit [IsTotallyReal F] in
theorem PELProductSurface.spectral (h : PELProductSurface a σ c β hb centres) :
    PELSpectralSurface a σ c β hb centres := by
  intro ha cm neg pos other pol pel red simple L hod dim Y hY ctr ℓ hl
  obtain ⟨b,van⟩ := h ha cm neg pos other pol pel red simple L hod dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov _ _ _
  obtain ⟨φ,hφ⟩ := Sim.Geometric.integral_splitting ![c,1,1] st τ ex
  exact pelProductSpectral.split β _ t hb (centres ℓ t large ne) st τ Y φ hφ
    (van t gt large ne st τ ex cov φ hφ)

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
theorem odd_pel_product
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (β : Picard.Sim.Away.Quadratic.AdelicBase F) (hb : IsInducing β.equiv)
    (centres : Picard.PELSpectrum F)
    (surface : Picard.PELProductSurface B.a σ (Units.mk0 a sig.nonzero) β hb centres)
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    (transfer : normalizedTransfer (r := r.divisionPlace) (Z₁) recD family)
    (bound : divisionConductorBound (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment family ι)
    (comparison : ∀ h ∈ family, h.swanBound ι) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  exact odd_pel_spectral (B := B) (m := m) (family := family) (ι := ι) sig dim hd r
    ambient plane mp β hb centres surface.spectral recD transfer bound good comparison

end
end ACSP.Arithmetic

