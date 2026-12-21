import ACSP.HeckePathAction
import ACSP.HeckeCoveringMaps
import ACSP.OddPrincipalLevel

/-! # Theorem B at odd ramification with the geometric Hecke action

The surface input is the vanishing of ordinary H¹ localized for the
action by the two maps at intersection level. The identification of
this action with the sums used for separation is proved in Lean. -/
namespace ACSP.Picard.Sim.Ball
open Singular Labels CosetInduction Filter LocalLevel PullSystem.Descent
noncomputable section
variable {Γ I X D k : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {q : ℕ} [Fintype I]
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
variable {a : GroupAt ℚ_[t] I}
open Copies
set_option maxHeartbeats 1100000

namespace Correspondence
variable {Z : Type} [TopologicalSpace Z]
variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ j, ProperlyDiscontinuousSMul Γ (Copies τ X D j)]
    [∀ j, IsCancelSMul Γ (Copies τ X D j)]

open LocalInertia Weil Generation ClassSet
attribute [local instance] PrincipalLevelSpectrum.ringZ
local notation "R" j => Subring.center (HeckeFunction (fullLevel t I j) k)

variable (P : ∀ j, PrincipalLevelSpectrum t I k j)

def vanishing (tk : (t:k) ≠ 0) (τ : Γ →* GroupAt ℚ_[t] I) (X D : Type)
    [MulAction Γ X] [TopologicalSpace D] [MulAction Γ D] [T2Space D] [ContractibleSpace D]
    [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ j, ProperlyDiscontinuousSMul Γ (Copies τ X D j)]
    [∀ j, IsCancelSMul Γ (Copies τ X D j)] : Prop :=
  ∀ η : Torus ℚ_[t] I →* kˣ, GenericRegular η → WeilRegular (torusParameter η⁻¹) →
    (Set.range (toralImage η⁻¹)).Finite →
    ∃ᶠ j in atTop, ∀ a : Ideal (R j), ∀ [_ha : a.IsMaximal],
      a.comap (P j).specialize = RingHom.ker ((P j).eval (torusParameter η⁻¹)) →
        localized (τ := τ) (X := X) (D := D) tk j a

theorem vanishing.principal [ContractibleSpace D] (tk : (t:k) ≠ 0)
    (h : vanishing P tk τ X D) : Copies.principalVanishing P τ X D := by
  intro η gen reg fin
  apply (h η gen reg fin).mono
  intro j v n hn eq
  exact (localized_iff tk n).mp (v n eq)

end Correspondence
end
end ACSP.Picard.Sim.Ball

namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Ball
open scoped Matrix NumberField.AdeleRing
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space
variable (t : ℕ) [Fact t.Prime] (H : Mat (QuadraticAlgebra F a 0))
local notation "G" => awayGroup t H
local notation "M" => full t H
local notation "δ" => diagonalAway t H

variable [Fintype I] [Field k]

def correspondenceAtLevels (tk : (t:k) ≠ 0) (P : ∀ j, PrincipalLevelSpectrum t I k j) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) [ContractibleSpace Y.D] : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
    let r := (atSplit τ (fun _ => 1)).comp (GU H).subtype
    let X := (G) ⧸ U.toSubgroup
    ∀ [_hp : ∀ q, ProperlyDiscontinuousSMul (GU H) (Copies r X Y.D q)]
      [_hf : ∀ q, IsCancelSMul (GU H) (Copies r X Y.D q)],
      Correspondence.vanishing P tk r X Y.D

theorem correspondenceAtLevels.principal (tk : (t:k) ≠ 0)
    (P : ∀ j, PrincipalLevelSpectrum t I k j) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H))
    [ContractibleSpace Y.D] (van : correspondenceAtLevels t H tk P τ Y) :
    principalAtLevels t H P τ Y := by
  obtain ⟨W,h⟩ := van
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
  intro r X hp hf
  exact Correspondence.vanishing.principal P tk (h U le cp)

end
end ACSP.Picard.Sim.Away.Quadratic

/-! # Surface input stated on the actual singular cohomology of the quotient -/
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

def CorrespondenceSurface (c : Fˣ) : Prop :=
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
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ∀ ne : ℓ ≠ t, ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    ∃ spec : ∀ j, Sim.Ball.PrincipalLevelSpectrum t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)) j,
      Sim.Away.Quadratic.correspondenceAtLevels t (diagonalForm a d) (distinct_coefficients ne) spec τ Y

open Sim Shear
variable {a σ} {c : Fˣ}

set_option maxHeartbeats 2900000 in
theorem CorrespondenceSurface.principal (van : CorrespondenceSurface a σ c) :
    PrincipalLevelSurface a σ c := by
  let d : Fin 3 → Fˣ := ![c,1,1]
  intro ha cm neg pos other pol pel red simple L hod dim Y hY
  have hy := (realizes_class_iff ha d σ neg pos other L Y).mp hY
  obtain ⟨φ,u,hp⟩ := positive_extension ha σ
  obtain ⟨R,hr⟩ := complex_basis (fun i => σ (d i).val) neg pos
  have eq : Sim.pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d) :=
    hr.trans (form_at u d).symm
  obtain ⟨f,actf⟩ := Realizes.equivariant d hy (realizes_polarized ha d σ other φ u hp eq)
  let e := f.trans (toBall φ (conjugate_quadratic ha φ) eq)
  have : ContractibleSpace Y.D := e.contractibleSpace_iff.mpr Ball.negative_contractible
  intro ℓ hl
  obtain ⟨b,h⟩ := van ha cm neg pos other pol pel red simple L hod dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split dual model
  obtain ⟨P,vanish⟩ := h t gt large ne st τ ex cov split dual model
  exact ⟨P,Sim.Away.Quadratic.correspondenceAtLevels.principal t (diagonalForm a d)
    (distinct_coefficients ne) P τ Y vanish⟩

end
end ACSP.Picard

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
theorem odd_correspondence
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (surface : Picard.CorrespondenceSurface B.a σ (Units.mk0 a sig.nonzero))
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    (transfer : normalizedTransfer (r := r.divisionPlace) (Z₁) recD family)
    (bound : divisionConductorBound (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment family ι)
    (comparison : ∀ h ∈ family, h.swanBound ι) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  exact odd_principal_level (B := B) (m := m) (family := family) (ι := ι) sig dim hd r
    ambient plane mp surface.principal recD transfer bound good comparison

end
end ACSP.Arithmetic
