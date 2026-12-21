import ACSP.SplitResidualInput
import ACSP.TateTraceCongruence

/-! # A Tate module with the prescribed Hecke traces modulo the maximal ideal -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}


variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))


open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "V₀" => withScalars J.points.scalar Y.level.toSubgroup
variable (σ : order (PadicAlgCl 2) →+* Coeff 2)
    (f : forms J Y) (a : away S E → PadicAlgCl 2)


local notation "Rec" => QuadraticForms.quadraticReciprocity F

def TateCongruence (r : Pl) : Prop :=
  ∃ ξ : Galois F →* GL (Fin 2) K₂,
    OneTateLattice (integralGalois r) ((Rec).decomposition r) ξ ∧
    ∀ q : away S E, degreeOne q.val.val →
      ‖a q - (ξ ((Rec).frob q.val.val)).val.trace‖ < 1

theorem GenericAttachment.tate_congruence (big : S ∈ cofinite) (fin : E.Finite)
    (h : GenericAttachment J d S Y reg m σ f a (fun _ => TateCongruence S a r)) :
    GenericAttachment J d S Y reg m σ f a
      (OneResidualModel (integralGalois r) ((Rec).decomposition r) σ) := by
  obtain ⟨π,ct,tr,det,ur,cmp⟩ := h
  refine ⟨π,ct,tr,det,ur,fun mv => ?_⟩
  obtain ⟨fac,cong⟩ := cmp mv
  refine ⟨fac,fun irr => ?_⟩
  obtain ⟨ξ,tate,near⟩ := cong irr
  apply tate.near
  filter_upwards [big,fin.compl_mem_cofinite] with v hv out
  let q : away S E := ⟨⟨v,hv⟩,out⟩
  intro one
  have close := near q one
  rw [tr q] at close
  exact close

theorem GenericAttachment.tate
    (h : GenericAttachment J d S Y reg m σ f a
      (OneTateLattice (integralGalois r) ((Rec).decomposition r))) :
    GenericAttachment J d S Y reg m σ f a
      (OneResidualModel (integralGalois r) ((Rec).decomposition r) σ) := by
  obtain ⟨π,ct,tr,det,ur,cmp⟩ := h
  refine ⟨π,ct,tr,det,ur,fun mv => ?_⟩
  obtain ⟨fac,tate⟩ := cmp mv
  exact ⟨fac,fun irr => (tate irr).residual σ⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
