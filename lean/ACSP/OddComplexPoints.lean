import ACSP.AdelicOrbitMaps
import ACSP.OddCorrespondence

/-! # Theorem B at odd ramification from vanishing on complex points

Use the ordinary finite-level statement with a single sufficiently
small adelic bound. Uniformization needs to describe the quotient
topology and the orbits, with no additional comparison on H¹. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {I Γ R D k : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    [Field k] {t : ℕ} [Fact t.Prime] [Fintype I] {q : ℕ} {a : GroupAt ℚ_[t] I}
    (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : Subgroup R)
local notation "G" => GroupAt ℚ_[t] I
local notation "P" q => LocalLevel.principal t I q
local notation "J" q:max a:max => LocalLevel.intersection q a
local notation "Y" q => Space δ τ U D (P q)
local notation "M" q:max a:max => Space δ τ U D (J q a)

attribute [local instance] PrincipalLevelSpectrum.ringZ
variable [TopologicalSpace R] [IsTopologicalGroup R] [ContinuousConstSMul Γ D]
local notation "Z" j => Subring.center (HeckeFunction (fullLevel t I j) k)

def vanishingAtComplex (P' : ∀ j, PrincipalLevelSpectrum t I k j)
    (D : Type) [TopologicalSpace D] [MulAction Γ D] [ContinuousConstSMul Γ D] : Prop :=
  ∃ N : OpenSubgroup (R × G), ∀ U : OpenSubgroup R, IsCompact (U : Set R) →
    ∀ j : ℕ, U.toSubgroup.prod (fullLevel t I j) ≤ N.toSubgroup →
    ∃ (X : OrbitSpace δ τ U.toSubgroup D (P j))
      (L : ∀ a, OrbitSpace δ τ U.toSubgroup D (J j a)),
    ∀ η : Torus ℚ_[t] I →* kˣ, GenericRegular η → WeilRegular (torusParameter η⁻¹) →
      (Set.range (toralImage η⁻¹)).Finite →
      ∀ n : Ideal (Z j), ∀ [_hn : n.IsMaximal],
        n.comap (P' j).specialize = RingHom.ker ((P' j).eval (torusParameter η⁻¹)) →
        (OrbitSpace.diagram U.isOpen X L).localized n

set_option maxHeartbeats 2300000 in
theorem vanishingAtComplex.levels [T2Space D] [LocallyCompactSpace D] [ContractibleSpace D]
    (P' : ∀ j, PrincipalLevelSpectrum t I k j) (tk : (t:k) ≠ 0)
    (van : vanishingAtComplex δ τ P' D) :
    ∃ W : OpenSubgroup R, ∀ U : OpenSubgroup R, U ≤ W → IsCompact (U : Set R) →
    let _ : MulAction Γ (R ⧸ U.toSubgroup) := MulAction.compHom _ δ
    ∀ [_hp : ∀ q, ProperlyDiscontinuousSMul Γ (Copies τ (R ⧸ U.toSubgroup) D q)]
      [_hf : ∀ q, IsCancelSMul Γ (Copies τ (R ⧸ U.toSubgroup) D q)],
      Correspondence.vanishing P' tk τ (R ⧸ U.toSubgroup) D := by
  obtain ⟨N,h⟩ := van
  obtain ⟨B,deep⟩ := product_refinement N
  refine ⟨B,?_⟩
  intro U le cp
  let _ : MulAction Γ (R ⧸ U.toSubgroup) := MulAction.compHom _ δ
  intro inst hp hf η gen reg fin
  apply Eventually.frequently
  filter_upwards [deep] with j hj
  have small : U.toSubgroup.prod (fullLevel t I j) ≤ N.toSubgroup := by
    intro g hg
    obtain ⟨u,v⟩ := Subgroup.mem_prod.mp hg
    exact hj (Subgroup.mem_prod.mpr ⟨le u,v⟩)
  obtain ⟨X,L,loc⟩ := h U cp j small
  intro n hn eq
  exact ((OrbitSpace.diagram U.isOpen X L).localized_iff (fun _ _ => rfl) tk n).mp
    (loc η gen reg fin n eq)

end
end ACSP.Picard.Sim.Ball.DoubleCosets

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


def complexAtLevels (P : ∀ j, PrincipalLevelSpectrum t I k j) (τ : I → E →+* ℚ_[t])
    (Y : Domain (GU H)) : Prop :=
  let _ : IsTopologicalGroup (G) :=
    (awayEquiv t H).toHomeomorph.isInducing.isTopologicalGroup (awayEquiv t H)
  DoubleCosets.vanishingAtComplex δ ((atSplit τ (fun _ => 1)).comp (GU H).subtype) P Y.D

theorem complexAtLevels.correspondence (tk : (t:k) ≠ 0)
    (P : ∀ j, PrincipalLevelSpectrum t I k j) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H))
    [ContractibleSpace Y.D] (van : complexAtLevels t H P τ Y) :
    correspondenceAtLevels t H tk P τ Y := by
  let _ : IsTopologicalGroup (G) :=
    (awayEquiv t H).toHomeomorph.isInducing.isTopologicalGroup (awayEquiv t H)
  exact DoubleCosets.vanishingAtComplex.levels δ
    ((atSplit τ (fun _ => 1)).comp (GU H).subtype) P tk van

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

def ComplexSurface (c : Fˣ) : Prop :=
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
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    ∃ spec : ∀ j, Sim.Ball.PrincipalLevelSpectrum t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)) j,
      Sim.Away.Quadratic.complexAtLevels t (diagonalForm a d) spec τ Y

open Sim Shear
variable {a σ} {c : Fˣ}

set_option maxHeartbeats 1900000 in
omit [IsTotallyReal F] in
theorem ComplexSurface.correspondence (van : ComplexSurface a σ c) :
    CorrespondenceSurface a σ c := by
  let d : Fin 3 → Fˣ := ![c,1,1]
  intro ha cm neg pos other pol pel red simple L hod dim Y hY ctr ℓ hl
  obtain ⟨b,h⟩ := van ha cm neg pos other pol pel red simple L hod dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split dual model
  obtain ⟨P,vanish⟩ := h t gt large ne st τ ex cov split dual model
  exact ⟨P,Sim.Away.Quadratic.complexAtLevels.correspondence t (diagonalForm a d)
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
theorem odd_complex_points
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (surface : Picard.ComplexSurface B.a σ (Units.mk0 a sig.nonzero))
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
