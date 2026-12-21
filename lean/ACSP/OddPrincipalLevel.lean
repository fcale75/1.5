import ACSP.PrincipalHeckeVanishing
import ACSP.OddConductorBound

/-! # Ordinary H¹ of the Picard surface with its explicit Hecke action

The disappearance of the localized cohomology is the external input.
The covering hypothesis for the cochain formula follows from the
matrix bounds on the symmetric domain and torsion freeness. -/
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

def principalAtLevels (P : ∀ j, PrincipalLevelSpectrum t I k j) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
    let r := (atSplit τ (fun _ => 1)).comp (GU H).subtype
    let X := (G) ⧸ U.toSubgroup
    ∀ [_hp : ∀ q, ProperlyDiscontinuousSMul (GU H) (Copies r X Y.D q)]
      [_hf : ∀ q, IsCancelSMul (GU H) (Copies r X Y.D q)],
      Copies.principalVanishing P r X Y.D

set_option maxHeartbeats 2200000 in
theorem separated_of_principal [Nonempty I] [IsAlgClosed k]
    {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (L : Type) [Field L] [Finite L] [Algebra L k] [Algebra.IsAlgebraic L k]
    (Y : Domain (GU A.val))
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    (P : ∀ j, PrincipalLevelSpectrum t I k j) (van : principalAtLevels t A.val P τ Y) :
    separated t A.val k τ Y := by
  obtain ⟨W,h⟩ := van
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
    Cosets.left (diagonalAway t A.val) U.toSubgroup
  let r := (atSplit τ (fun _ => 1)).comp (GU A.val).subtype
  let X := (awayGroup t A.val) ⧸ U.toSubgroup
  have : IsTopologicalGroup (awayGroup t A.val) :=
    (awayEquiv t A.val).toHomeomorph.isInducing.isTopologicalGroup (awayEquiv t A.val)
  have hp : ProperlyDiscontinuousSMul (GU A.val) (Copies r X Y.D 0) :=
    (integral_level t A.val).proper_of_bounds (H := A) cov bounds cp
      (pullLevel t A.val (full t A.val).base).isOpen
  let _ : ∀ q, ProperlyDiscontinuousSMul (GU A.val) (Copies r X Y.D q) :=
    fun q => Copies.proper q
  have free : Cosets.Free (diagonalAway t A.val) (atSplit τ (fun _ => 1)) U.toSubgroup :=
    Cosets.free_split _ _ _ _ (Classical.arbitrary I)
  let _ : ∀ q, IsCancelSMul (GU A.val) (Copies r X Y.D q) :=
    fun q => free.cancel q (by infer_instance)
  exact Copies.principalVanishing.separation P L tk (h U le cp)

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

def PrincipalLevelSurface (c : Fˣ) : Prop :=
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
      Sim.Away.Quadratic.principalAtLevels t (diagonalForm a d) spec τ Y

open Sim Shear
variable {a σ} {c : Fˣ}

set_option maxHeartbeats 2900000 in
theorem PrincipalLevelSurface.separation (van : PrincipalLevelSurface a σ c)
    (hc : σ c.val < 0) (oc : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val) :
    FixedSeparation a c := by
  intro ha cm
  let d : Fin 3 → Fˣ := ![c,1,1]
  have neg : σ (d 0).val < 0 := hc
  have pos (i : Fin 3) (ne : i ≠ 0) : 0 < σ (d i).val := by
    fin_cases i
    · exact (ne rfl).elim
    · simp [d]
    · simp [d]
  have other (ν : F →+* ℝ) (n : ν ≠ σ) (i : Fin 3) : 0 < ν (d i).val := by
    fin_cases i <;> simp [d,oc ν n]
  obtain ⟨L⟩ := (real_isometry_orbit ha d σ neg pos other).1
  obtain ⟨Y,hY⟩ := classDomain_exists ha d σ neg pos other L
  have hy := (realizes_class_iff ha d σ neg pos other L Y).mp hY
  intro ℓ hl
  obtain ⟨b,h⟩ := van ha cm neg pos other (diagonal_polarized ha d σ)
    (Sim.Geometric.pel_functor d) (Sim.Geometric.reduced_simple d a)
    (Sim.Geometric.simple_geometric d a) L (hodge_conditions ha d σ neg pos other L)
    (positive_dimension ha d L σ neg pos other) Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  have : Nonempty (F →ₐ[ℚ] ℚ_[t]) := Fintype.card_pos_iff.mp
    (by rw [hf.count]; exact Module.finrank_pos)
  obtain ⟨φ,u,hp⟩ := positive_extension ha σ
  obtain ⟨R,hr⟩ := complex_basis (fun i => σ (d i).val) neg pos
  have eq : Sim.pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d) :=
    hr.trans (form_at u d).symm
  obtain ⟨f,actf⟩ := Realizes.equivariant d hy (realizes_polarized ha d σ other φ u hp eq)
  let e := f.trans (toBall φ (conjugate_quadratic ha φ) eq)
  have act (g : GU (diagonalForm a d)) (x : Y.D) : e (g • x) = g • e x := by
    rw [show e (g • x) = toBall φ (conjugate_quadratic ha φ) eq (f (g • x)) from rfl,
      actf,toBall_act]
    rfl
  have bounds := transfer_bounds (Y := Y) (Y' := domainAt φ (conjugate_quadratic ha φ) eq)
    e act (all_bounds ha u eq other)
  have cov := EmbeddingPrime.quadratic hf τ ex
  obtain ⟨spec,vanish⟩ := h t gt large ne st τ ex cov (Sim.Geometric.split_functor d st τ ex)
    (Sim.Geometric.selfDual_at_split d st τ ex) (Sim.Geometric.integral_model d st τ ex)
  exact ⟨Y,hy,Sim.Away.Quadratic.separated_of_principal t
    (A := GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)) (ZMod ℓ) Y bounds cov
    (distinct_coefficients ne) spec vanish⟩

end
end ACSP.Picard


/-! # Odd ramification with localization on singular cohomology of the complex surface -/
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
theorem odd_principal_level
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (surface : Picard.PrincipalLevelSurface B.a σ (Units.mk0 a sig.nonzero))
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    (transfer : normalizedTransfer (r := r.divisionPlace) (Z₁) recD family)
    (bound : divisionConductorBound (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment family ι)
    (comparison : ∀ h ∈ family, h.swanBound ι) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  have sep := Picard.PrincipalLevelSurface.separation (a := B.a) (σ := σ)
    (c := Units.mk0 a sig.nonzero) surface sig.2.1 sig.other
  apply odd_separated_conductor (B := B) (m := m) (family := family) (ι := ι)
    sig dim hd r ambient plane mp sep recD transfer bound good
  intro h hs ρ atGood tame
  exact atGood.conductor_le_two r.prime r.prime_odd r.over (comparison h hs) tame

end
end ACSP.Arithmetic

