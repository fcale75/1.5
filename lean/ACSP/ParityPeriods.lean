import ACSP.ParityTateScheme
import ACSP.PeriodTateComparison

/-! # Local inputs at two using a kernel scheme or semistable periods -/
namespace ACSP.TwoLines.Period
open Matrix OddDivision FiniteIdeles
open scoped Matrix
noncomputable section
local notation "L" => PadicAlgCl 2
variable {K I J : Type} [Field K] {π : Galois K →* GL (Fin 2) (PadicAlgCl 2)}
    {D : Filtered (PadicAlgCl 2) I J}

def withMonodromy (π : Galois K →* GL (Fin 2) L) : Prop :=
  ∃ (I J : Type) (_ : Finite I) (D : Filtered L I J),
    D.N ≠ 0 ∧ Nonempty (Matrices π D)

theorem withMonodromy.comparison (h : withMonodromy π) : NonzeroMonodromy π := by
  obtain ⟨I,J,fin,D,nz,⟨P⟩⟩ := h
  exact P.monodromy nz

theorem withMonodromy.tate_map (h : withMonodromy π) :
    ∃ A : Two L, TateMap π 1 A ∧ A ≠ 0 ∧ A*A = 0 := by
  obtain ⟨I,J,fin,D,nz,⟨P⟩⟩ := h
  have : Nonempty I := by
    by_contra no
    exact nz (funext fun i => (no ⟨i⟩).elim)
  obtain ⟨A,a,e⟩ := P.lift 1 D.N D.monodromy
  refine ⟨A,a,fun zero => nz (e.symm.trans (zero ▸ P.image_zero 1)),?_⟩
  have b : TateMap π (1+1) (A*A) := by
    intro g
    rw [Matrix.mul_assoc,a,Matrix.mul_smul,← Matrix.mul_assoc,a,Matrix.smul_mul,
      Matrix.mul_assoc,smul_smul,pow_add]
  apply P.faithful _ _ b
  rw [P.image_mul _ _ _ _ a a,e]
  exact funext (square_zero D.s D.φ D.N D.relation)

end
end ACSP.TwoLines.Period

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

def DivisionPeriodInput (dv : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal) : Prop :=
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
        (fun ρ => TwoLines.Period.withMonodromy (ρ.comp ((Rec).decomposition r)))

theorem DivisionPeriodInput.generic {dv : B.divisionAt r} {two : (2 : 𝓞 F) ∈ r.asIdeal}
    (h : DivisionPeriodInput J d S σ dv two) : DivisionGenericInput J d S σ dv two := by
  intro E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig lam chr
  obtain ⟨π,ct,tr,det,off,cmp⟩ := h E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig lam chr
  refine ⟨π,ct,tr,det,off,fun mv => ?_⟩
  obtain ⟨fac,localData⟩ := cmp mv
  exact ⟨fac,fun irr => (localData irr).comparison⟩

end AtOdd

def ParityPeriodComparison (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    splitNewvectors d J A ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.SplitTateSchemeInput J d (eligible d A)
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction) ∧
    (∀ dv : B.divisionAt v, AtOdd.DivisionPeriodInput J d (eligible d A) AtOdd.reduction dv two)

theorem ParityPeriodComparison.models {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (forms : ParityPeriodComparison d J v two) : ParitySchemeComparison d J v two := by
  obtain ⟨b,h⟩ := forms
  refine ⟨b,fun A gt => ?_⟩
  obtain ⟨split,good,division⟩ := h A gt
  exact ⟨split,good,fun dv => AtOdd.DivisionPeriodInput.generic _ _ _ _ (division dv)⟩

end FiniteIsometries
end
end ACSP.Arithmetic
