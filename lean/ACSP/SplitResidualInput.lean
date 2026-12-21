import ACSP.ParityGenericComparison
import ACSP.OneResidualModel

/-! # One residual comparison at the split place above two -/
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

def SplitResidualInput : Prop :=
  ∀ (E A : Set Pl), E.Finite → ∀ hr : r ∈ E, A ⊆ E → r ∉ A →
    ∀ (reg : ∀ q : A, regularAt B q.val), (∀ q : A, degreeOne q.val) →
    ∀ (m : A → ℕ) (_ : A) (Y : L.Box), Y.U r = U.U →
    (∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q)) →
    ∀ un : regularOff J d Y E, ∀ f : forms J Y, f ≠ 0 → cuspidal J Y f →
    ∀ a : away S E → K₂, eigen J d S Y f a hr un →
      GenericAttachment J d S Y reg m σ f a
        (OneResidualModel (integralGalois r) ((Rec).decomposition r) σ)


theorem GenericAttachment.residual
    (h : GenericAttachment J d S Y reg m σ f a
      (OneResidualModel (integralGalois r) ((Rec).decomposition r) σ)) :
    FactorAttachment J d S Y reg m σ f a
      (fun ρ => HasModel (integralGalois r) ((Rec).decomposition r)
        ((GeneralLinearGroup.map σ).comp ρ)) := by
  obtain ⟨π,ct,tr,det,ur,cmp⟩ := h
  let M := Hecke.integralModel π ct
  refine ⟨M.τ,M.cont,fun q => (tr q).trans (M.trace _).symm,?_,?_,?_⟩
  · filter_upwards [det] with v hv using (M.det _).trans hv
  · intro v out
    rw [M.kernel]
    exact ur v out
  · intro mv
    obtain ⟨fac,model⟩ := cmp mv
    refine ⟨fac.integral J d Y reg f M,fun irr => ?_⟩
    exact (model (fun N => M.absolute N σ irr)).transfer ct M irr

set_option maxHeartbeats 480000 in
theorem SplitResidualInput.cuspidal (hd : B.definite) (norm : B.NormTheorem)
    (h : SplitResidualInput J d S U σ) :
    CuspidalInput J d S (Rec) (HasModel (integralGalois r) ((Rec).decomposition r)) U σ := by
  intro E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig
  have fac := GenericAttachment.residual J d S Y reg m σ x a
    (h E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig)
  have cl := FactorAttachment.classical J d S Y reg m σ x a hd norm one fac
  obtain ⟨ρ,ct,tr,rest⟩ := ClassicalAttachment.reduce J d S (Rec) Y reg m σ x a one nz cl
  refine ⟨ρ,ct,tr,fun mv => ?_⟩
  obtain ⟨inertia,det,transfer,model⟩ := rest mv
  exact ⟨inertia,det,transfer,fun irr => ComparisonAtTwo.split _ _ (model irr)⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
