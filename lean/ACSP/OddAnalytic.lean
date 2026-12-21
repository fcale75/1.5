import ACSP.PELAnalyticVanishing

/-! # Theorem B at odd ramification from vanishing on the full tower

The surface hypothesis has no finite-level Hecke action, map of centres,
choice of charts or comparison of transfer maps. It concerns ordinary
cohomology in degree one of the analytic adelic quotients. -/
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

def PELAnalyticSurface (c : Fˣ)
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
    ∀ (φ : Sim.Geometric.groupOver ℚ_[t] a d ≃ₜ* Sim.GroupAt ℚ_[t] (F →ₐ[ℚ] ℚ_[t])),
      Sim.Geometric.IntegralSplitting d st τ φ →
      pelAnalyticVanishing naturalAdelicBase d t naturalAdelicBase_inducing
        (centres ℓ t large ne) st φ Y

variable {a σ} {c : Fˣ} {centres : PELSpectrum F}

set_option maxHeartbeats 3300000 in
omit [IsTotallyReal F] in
theorem PELAnalyticSurface.correspondence (h : PELAnalyticSurface a σ c centres) :
    CorrespondenceSurface a σ c := by
  intro ha cm neg pos other pol pel red simple L hod dim Y hY ctr ℓ hl
  obtain ⟨b,van⟩ := h ha cm neg pos other pol pel red simple L hod dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split dual model
  obtain ⟨φ,hφ⟩ := Sim.Geometric.integral_splitting ![c,1,1] st τ ex
  exact ⟨_,pelAnalyticVanishing.correspondence naturalAdelicBase _ t naturalAdelicBase_inducing
    (centres ℓ t large ne) st τ Y φ hφ (distinct_coefficients ne)
    (van t gt large ne st τ ex cov split dual model φ hφ)⟩

theorem PELAnalyticSurface.separation (h : PELAnalyticSurface a σ c centres)
    (neg : σ c.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val) :
    FixedSeparation a c :=
  h.correspondence.principal.separation neg other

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
theorem odd_analytic
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (centres : Picard.PELSpectrum F)
    (surface : Picard.PELAnalyticSurface B.a σ (Units.mk0 a sig.nonzero) centres)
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

