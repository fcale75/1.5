import ACSP.ParityGeneric

/-! # Characteristic-zero Galois input when every odd place splits -/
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

def SplitGenericInput : Prop :=
  ∀ (E A : Set Pl), E.Finite → ∀ hr : r ∈ E, A ⊆ E → r ∉ A →
    ∀ (reg : ∀ q : A, regularAt B q.val), (∀ q : A, degreeOne q.val) →
    ∀ (m : A → ℕ) (_ : A) (Y : L.Box), Y.U r = U.U →
    (∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q)) →
    ∀ un : regularOff J d Y E, ∀ f : forms J Y, f ≠ 0 → cuspidal J Y f →
    ∀ a : away S E → K₂, eigen J d S Y f a hr un →
      GenericAttachment J d S Y reg m σ f a
        (fun ρ => LatticeAtTwo.FiniteFlatLattices (integralGalois r) (ρ.comp ((Rec).decomposition r)))


def DivisionGenericInput (dv : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal) : Prop :=
  ∀ (E A : Set Pl), E.Finite → ∀ hr : r ∈ E, A ⊆ E → r ∉ A →
    ∀ (reg : ∀ q : A, regularAt B q.val), (∀ q : A, degreeOne q.val) →
    ∀ (m : A → ℕ) (_ : A) (Y : L.Box), Y.U r = (DivisionReduction.atReduction J dv two).U →
    (∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q)) →
    ∀ un : regularOff J d Y E, ∀ f : forms J Y, f ≠ 0 → cuspidal J Y f →
    ∀ a : away S E → K₂, eigen J d S Y f a hr un →
    (∃ mu : Balls.Principal (chosen J d reg) m → order K₂,
      ∀ z, ClassSet.translate K₂ _ _ (shift J d reg m z) f = (mu z).val • f) →
    NormEigenform (L.factor r).incl (P.norms.n r) (localUnits r) f →
      GenericAttachment J d S Y reg m σ f a
        (fun ρ => TwoLines.NonzeroMonodromy (ρ.comp ((Rec).decomposition r)))

theorem SplitGenericInput.factors (h : SplitGenericInput J d S U σ) :
    SplitFactorInput J d S U σ := by
  intro E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig
  exact GenericAttachment.integral J d S Y reg m σ x a
    (fun M h => LatticeAtTwo.FiniteFlatLattices.torsion M ((Rec).decomposition r) h)
    (h E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig)

theorem DivisionGenericInput.factors {dv : B.divisionAt r} {two : (2 : 𝓞 F) ∈ r.asIdeal}
    (h : DivisionGenericInput J d S σ dv two) : DivisionFactorInput J d S σ dv two := by
  intro E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig lam chr
  exact GenericAttachment.integral J d S Y reg m σ x a
    (fun M h => NonzeroMonodromy.special M ((Rec).decomposition r) h)
    (h E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig lam chr)

end AtOdd

def ParityGenericComparison (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    splitNewvectors d J A ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.SplitGenericInput J d (eligible d A)
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction) ∧
    (∀ dv : B.divisionAt v, AtOdd.DivisionGenericInput J d (eligible d A) AtOdd.reduction dv two)

theorem ParityGenericComparison.newvectors {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (h : ParityGenericComparison d J v two) : ParityNewvectorComparison d J v two := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun A large => ?_⟩
  obtain ⟨split,ns,dv⟩ := hb A large
  exact ⟨split,fun n => AtOdd.SplitGenericInput.factors _ _ _ _ _ (ns n),
    fun t => AtOdd.DivisionGenericInput.factors _ _ _ _ (dv t)⟩

end FiniteIsometries
end
end ACSP.Arithmetic
