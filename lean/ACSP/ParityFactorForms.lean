import ACSP.ParityFactorComparison
import ACSP.ParityTraceForms

/-! # Using the same global representation at all prescribed primes -/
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

def FactorAttachment (atTwo : (Galois F →* GL (Fin 2) (order K₂)) → Prop) : Prop :=
  ∃ ρ : Galois F →* GL (Fin 2) (order K₂), (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    (∀ q : away S E, a q = (ρ ((Rec).frob q.val.val)).val.trace.val) ∧
    (∀ᶠ v in cofinite, (ρ ((Rec).frob v)).val.det.val = (v.asIdeal.absNorm : K₂)) ∧
    (∀ v ∉ E, (Rec).inertia v ≤ ρ.ker) ∧
    (moves J d Y reg m f → FactorComparison J d Y reg f ρ ∧
      (Absolute ((GeneralLinearGroup.map σ).comp ρ) → atTwo ρ))


theorem FactorAttachment.classical {atTwo : (Galois F →* GL (Fin 2) (order K₂)) → Prop}
    (hd : B.definite) (norm : B.NormTheorem) (one : ∀ q : A, degreeOne q.val)
    (h : FactorAttachment J d S Y reg m σ f a atTwo) :
    ClassicalAttachment J d S (Rec) Y reg m σ f a atTwo := by
  obtain ⟨ρ,ct,tr,det,ur,localEq⟩ := h
  exact ⟨ρ,ct,tr,det,ur,fun mv =>
    ⟨FactorComparison.principal J d Y reg f ρ hd norm one (localEq mv).1,(localEq mv).2⟩⟩

def SplitFactorInput : Prop :=
  ∀ (E A : Set Pl), E.Finite → ∀ hr : r ∈ E, A ⊆ E → r ∉ A →
    ∀ (reg : ∀ q : A, regularAt B q.val), (∀ q : A, degreeOne q.val) →
    ∀ (m : A → ℕ) (_ : A) (Y : L.Box), Y.U r = U.U →
    (∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q)) →
    ∀ un : regularOff J d Y E, ∀ f : forms J Y, f ≠ 0 → cuspidal J Y f →
    ∀ a : away S E → K₂, eigen J d S Y f a hr un →
      FactorAttachment J d S Y reg m σ f a
        (fun ρ => LatticeAtTwo.TwoTorsion (integralGalois r) (ρ.comp ((Rec).decomposition r)))


def DivisionFactorInput (dv : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal) : Prop :=
  ∀ (E A : Set Pl), E.Finite → ∀ hr : r ∈ E, A ⊆ E → r ∉ A →
    ∀ (reg : ∀ q : A, regularAt B q.val), (∀ q : A, degreeOne q.val) →
    ∀ (m : A → ℕ) (_ : A) (Y : L.Box), Y.U r = (DivisionReduction.atReduction J dv two).U →
    (∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q)) →
    ∀ un : regularOff J d Y E, ∀ f : forms J Y, f ≠ 0 → cuspidal J Y f →
    ∀ a : away S E → K₂, eigen J d S Y f a hr un →
    (∃ mu : Balls.Principal (chosen J d reg) m → order K₂,
      ∀ z, ClassSet.translate K₂ _ _ (shift J d reg m z) f = (mu z).val • f) →
    NormEigenform (L.factor r).incl (P.norms.n r) (localUnits r) f →
      FactorAttachment J d S Y reg m σ f a
        (fun ρ => TwoLines.Special (ρ.comp ((Rec).decomposition r)))



theorem SplitFactorInput.trace (hd : B.definite) (norm : B.NormTheorem)
    (h : SplitFactorInput J d S U σ) : SplitTraceInput J d S (Rec) U σ := by
  intro E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig
  exact FactorAttachment.classical J d S Y reg m σ x a hd norm one
    (h E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig)

theorem DivisionFactorInput.trace {dv : B.divisionAt r} {two : (2 : 𝓞 F) ∈ r.asIdeal}
    (hd : B.definite) (norm : B.NormTheorem) (h : DivisionFactorInput J d S σ dv two) :
    DivisionTraceInput J d S (Rec) σ dv two := by
  intro E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig lam chr
  exact FactorAttachment.classical J d S Y reg m σ x a hd norm one
    (h E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig lam chr)

end AtOdd

def ParityFactorForms (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    twoSplitPlaces d J A ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.SplitFactorInput J d (eligible d A)
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction) ∧
    (∀ dv : B.divisionAt v, AtOdd.DivisionFactorInput J d (eligible d A) AtOdd.reduction dv two)



theorem ParityFactorForms.trace {two : (2 : 𝓞 F) ∈ v.asIdeal} (hd : B.definite) (norm : B.NormTheorem)
    (h : ParityFactorForms d J v two) : ParityTraceForms d J v two := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun A large => ?_⟩
  obtain ⟨split,ns,dv⟩ := hb A large
  exact ⟨split,fun n => AtOdd.SplitFactorInput.trace _ _ _ _ _ hd norm (ns n),
    fun t => AtOdd.DivisionFactorInput.trace _ _ _ _ hd norm (dv t)⟩

end FiniteIsometries
end
end ACSP.Arithmetic
