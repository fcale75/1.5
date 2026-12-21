import ACSP.ArtinAtTwo
import ACSP.ParityCuspidal
import ACSP.ParityAboveTwo
import ACSP.SampleCounting

/-! # Parity above two using only quadratic reciprocity over the ground field

At a division place the cyclic first inequality is proved in
CyclicNormComparison. The local condition on the attached
representation is vanishing of trace modulo two.
-/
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

def quadraticInput (F : Type) [Field F] [NumberField F] :
    QuadraticInput (QuadraticForms.quadraticReciprocity F) where
  artin χ sq lc pos := by
    obtain ⟨η,c,h⟩ := QuadraticForms.artin_quadratic lc pos sq
    exact ⟨η,c,fun v u => (h v u).2⟩
  cyclotomic := cyclo₂ F
  continuous := cyclo_continuous
  good _ h := cyclo_frob _ (Progression.primes_arithmetic prime_progressions) h

def twoSplitPlaces (d : Fin 3 → Fˣ) (J : LocalAlgebras B P) (A : AuxiliaryPrimes B 2) : Prop :=
  let C := QuadraticForms.quadraticReciprocity F
  ∀ l, ∀ r : eligible d A,
      let q := secondBall r.property.2.1.some d J r.property.1
      (firstGL d J (A.v l)).CuspidalAt C J.points.diagonal.range
        (secondGL r.property.2.1.some d J).toPlace GeneralLinearGroup.det (principalGL q.d.O q.m)

/-- Use one place above 2 where the local algebra differs from Hamilton's. -/
def SplitCuspidal (d : Fin 3 → Fˣ) (J : LocalAlgebras B P) : Prop :=
  let C := QuadraticForms.quadraticReciprocity F
  ∃ (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal), ¬ (B.divisionAt v ↔ Odd (localDegree v)) ∧
  ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    twoSplitPlaces d J A ∧
    AtOdd.localAttachment J d (eligible d A) C v two


theorem SplitCuspidal.of_split (two : (2 : 𝓞 F) ∈ v.asIdeal) (ns : ¬ B.divisionAt v)
    (degree : Odd (localDegree v))
    (h : let C := QuadraticForms.quadraticReciprocity F
         ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
           twoSplitPlaces d J A ∧
           AtOdd.CuspidalInput J d (eligible d A) C (HasModel (integralGalois v) (C.decomposition v))
             (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
               (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction) :
    SplitCuspidal d J := by
  obtain ⟨b,h⟩ := h
  refine ⟨v,two,fun e => ns (e.mpr degree),b,fun A gt => ?_⟩
  exact ⟨(h A gt).1,Or.inl ⟨ns,(h A gt).2⟩⟩

theorem SplitCuspidal.of_division (two : (2 : 𝓞 F) ∈ v.asIdeal) (dv : B.divisionAt v)
    (degree : Even (localDegree v))
    (h : let C := QuadraticForms.quadraticReciprocity F
         ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
           twoSplitPlaces d J A ∧
           AtOdd.CuspidalInput J d (eligible d A) C (TwoLines.TraceZero (C.decomposition v))
             (DivisionReduction.atReduction J dv two) AtOdd.reduction) :
    SplitCuspidal d J := by
  obtain ⟨b,h⟩ := h
  refine ⟨v,two,fun e => Nat.not_odd_iff_even.mpr degree (e.mp dv),b,fun A gt => ?_⟩
  exact ⟨(h A gt).1,Or.inr ⟨dv,(h A gt).2⟩⟩

/-- Compatibility with the earlier formulation taking the inequality as input. -/
theorem SplitCuspidal.of_cyclic_index (two : (2 : 𝓞 F) ∈ v.asIdeal) (dv : B.divisionAt v)
    (degree : Even (localDegree v))
    (_law : CyclicFirstInequality (QuadraticForms.quadraticReciprocity F) v two)
    (h : let C := QuadraticForms.quadraticReciprocity F
         ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
           twoSplitPlaces d J A ∧
           AtOdd.CuspidalInput J d (eligible d A) C (TwoLines.TraceZero (C.decomposition v))
             (DivisionReduction.atReduction J dv two) AtOdd.reduction) :
    SplitCuspidal d J :=
  SplitCuspidal.of_division two dv degree h

theorem SplitCuspidal.forms (h : SplitCuspidal d J) (τ : F →+* ℝ) (hd : B.definite)
    (norm : B.NormTheorem) : SplitParameters d J := by
  let C := QuadraticForms.quadraticReciprocity F
  obtain ⟨v,hv,wrong,b,h⟩ := h
  obtain ⟨count,pos,ch⟩ := sample_counting (arithmeticPrimes F)
  refine ⟨C,b,?_⟩
  intro A gt
  obtain ⟨attach,two⟩ := h A gt
  refine ⟨attach,parity_of_one J d _ _ C norm pos ch v hv wrong ?_⟩
  exact AtOdd.comparisons_of_classical J d _ _ C (QuadraticForms.quadratic_galois F) v hv
    (AtOdd.local_of_cuspidal J d _ _ C τ hd norm (AtOdd.eligible_cofinite d A)
      (quadraticInput F) (fun _ => rfl) v hv two)

end FiniteIsometries
end
end ACSP.Arithmetic
