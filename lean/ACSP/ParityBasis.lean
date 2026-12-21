import ACSP.ParityNormComponent

/-! # Constructing the classical system from individual cusp forms -/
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
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (hr : r ∈ E) (un : regularOff J d Y E)

variable (hd : B.definite) (norm : B.NormTheorem)
    (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))


open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "V₀" => withScalars J.points.scalar Y.level.toSubgroup
variable (σ : order (PadicAlgCl 2) →+* Coeff 2)
    (f : forms J Y) (a : away S E → PadicAlgCl 2)


include hd norm in
set_option maxHeartbeats 1000000 in
theorem classical_of_cuspidal (big : S ∈ cofinite)
    (abelian : QuadraticInput C) (surj : Function.Surjective σ)
    (cl : CuspidalInput J d S C M U σ) :
    ClassicalInput J d S good C M U := by
  intro E A fin hr sub out reg deg m t Y eq lev un
  obtain ⟨I,B₀,χ,lam,ev,joint⟩ := simultaneous J d S Y hr un hd norm reg m lev sub
  have attach (i : I) : attached J d S C M Y reg m σ (B₀ i) (χ i) := by
    by_cases cusp : cuspidal J Y (B₀ i)
    · exact cl E A fin hr sub out reg deg m t Y eq lev un (B₀ i) (B₀.ne_zero i) cusp (χ i) (ev i)
    exact attach_norm J d S C M Y hr un hd norm reg m lev σ _ _ (lam i) (joint i)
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
