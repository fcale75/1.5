import ACSP.DivisionHeckeBasis

/-! # Local compatibility only for simultaneous eigenforms of unramified norm type -/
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

open FiniteIdeles TwoLines

local notation "Oᵣ" => r.adicCompletionIntegers F

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (hr : r ∈ E) (un : regularOff J d Y E)

variable (hd : B.definite) (norm : B.NormTheorem)
    (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))


open Hecke
local notation "K₂" => PadicAlgCl 2
variable (σ : order (PadicAlgCl 2) →+* Coeff 2)
    (f : forms J Y) (a : away S E → PadicAlgCl 2)


def specialAttachment (r : Pl) : Prop :=
  ∃ ρ : Galois F →* GL (Fin 2) (order K₂), (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    (∀ q : away S E, a q = (ρ (C.frob q.val.val)).val.trace.val) ∧
    (moves J d Y reg m f →
      let τ := (GeneralLinearGroup.map σ).comp ρ
      TwoLines.outside C.inertia E ≤ τ.ker ∧ (∀ g, σ (ρ g).val.det = 1) ∧
      (∀ l : A, Nonempty (TwoLines.LocalTransfer (chosen J d reg l) f (inc J d reg l) σ
        τ (C.decomposition l.val) (localWild C l.val))) ∧
      (Absolute τ → TwoLines.Special (ρ.comp (C.decomposition r))))

def DivisionInput (dv : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal) : Prop :=
  ∀ (E A : Set Pl), E.Finite → ∀ hr : r ∈ E, A ⊆ E → r ∉ A →
    ∀ (reg : ∀ q : A, regularAt B q.val), (∀ q : A, degreeOne q.val) →
    ∀ (m : A → ℕ) (_ : A) (Y : L.Box), Y.U r = (DivisionReduction.atReduction J dv two).U →
    (∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q)) →
    ∀ un : regularOff J d Y E, ∀ f : forms J Y, f ≠ 0 → cuspidal J Y f →
    ∀ a : away S E → K₂, eigen J d S Y f a hr un →
    (∃ mu : Balls.Principal (chosen J d reg) m → order K₂,
      ∀ z, ClassSet.translate K₂ _ _ (shift J d reg m z) f = (mu z).val • f) →
    NormEigenform (L.factor r).incl (P.norms.n r) (localUnits r) f →
      specialAttachment J d S C Y reg m σ f a r

include hd norm in
set_option maxHeartbeats 1250000 in
theorem division_classical (dv : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal) (big : S ∈ cofinite)
    (abelian : QuadraticInput C) (surj : Function.Surjective σ)
    (cl : DivisionInput J d S C σ dv two) :
    ClassicalInput J d S good C (TwoLines.TraceZero (C.decomposition r))
      (DivisionReduction.atReduction J dv two) := by
  intro E A fin hr sub out reg deg m t Y eq lev un
  obtain ⟨I,B₀,χ,lam,ev,joint,chars⟩ :=
    division_basis J d S Y hr un hd norm reg m lev sub out dv two eq
  have attach (i : I) : attached J d S C (TwoLines.TraceZero (C.decomposition r)) Y reg m σ (B₀ i) (χ i) := by
    by_cases cusp : cuspidal J Y (B₀ i)
    · obtain ⟨ρ,ct,tr,loc⟩ := cl E A fin hr sub out reg deg m t Y eq lev un
        (B₀ i) (B₀.ne_zero i) cusp (χ i) (ev i) ⟨lam i,joint i⟩ (chars i)
      refine ⟨ρ,ct,tr,?_⟩
      intro mv
      obtain ⟨outside,det,transfer,sp⟩ := loc mv
      exact ⟨outside,det,transfer,fun abs => ComparisonAtTwo.division _ (sp abs)⟩
    exact attach_norm J d S C _ Y hr un hd norm reg m lev σ _ _ (lam i) (joint i)
      abelian t (ev i) cusp
  unfold attached at attach
  choose ρ ct agree loc using attach
  let H : TraceBasis (Coeff 2) J.points.diagonal.range
      (withScalars J.points.scalar Y.level.toSubgroup) (reps J d S Y hr un)
      (fun q => C.frob q.val.val) := {
    finite := finite_classes J Y hd norm r
    reps := representatives J d S Y hr un
    dense := frobenius_dense S C big fin
    K := K₂
    σ := σ
    surj := surj
    I := I
    B := B₀
    ρ := ρ
    ct := ct
    eigen := fun i q => by rw [ev,agree] }
  refine ⟨{
    S := reps J d S Y hr un
    H := H
    closed := (inferInstance : IsAlgClosed (PadicAlgCl 2))
    inc := inc J d reg
    principal := principal_at J d Y reg m lev
    lam := lam
    joint := joint
    places := good_at J d S good Y hr un
    apart := fun q _ hh => away_commute J d S Y hr un q hh reg sub t
    galois := fun i => loc i }⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
