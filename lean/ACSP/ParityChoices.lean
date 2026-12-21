import ACSP.ParityDefinite

/-! # Prescribing all levels once the splitting primes have been selected -/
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

variable {β : Dˣ} (cl : ClassicalInput J d S good C M U)
    (fin : E.Finite) (hr : r ∈ E) (sp : v ∈ E) (ne : v ≠ r)
    (ok : ∀ w ∉ E, UnramifiedAt J d β W Z w)
    (deg : ∀ w ∈ G, degreeOne w) (out : ∀ w ∈ G, w ∉ E)
    (X : Choices C E G ε)


set_option maxHeartbeats 1300000 in
include cl fin hr sp ne ok deg out in
theorem atChoices (c : Integral B v)
    (root : RootCharacter ε (radicand B (r.asIdeal.inertiaDeg ℤ) β)) :
    Balls.AtChoices (E := fun w : Pl => w.adicCompletion F) (data F).δ component
      P.norms.ν.ker.subtype P.norms.ν J.points.diagonal.range J.points.normOne.range
      J.points.scalar (R.withSigns J) W Z (twistBy J β) (r.asIdeal.inertiaDeg ℤ)
      Subtype.val C.frob (parityBalls J d S good) C.inertia (localWild C) M X := by
  let reg : ∀ q : X.D, RegularAt J d β W q.val :=
    fun q => (ok q.val (out _ (X.sub q.property))).reg
  have exc (w : Pl) (hw : w ∈ E) : w ∉ X.D :=
    Set.disjoint_right.mp X.disj (Or.inl hw)
  refine ⟨supported P (insert v X.D),places J d β reg,?_,
    supported_apart J d S good (X.fin.insert v),?_⟩
  · exact ⟨splitSet J d β R C c reg ne (exc _ sp) (exc _ hr)
      (fun q => prime_norm (deg _ (X.sub q.property))) root X.split⟩
  exact definite J d S good C M U cl fin hr sp ne ok deg X reg

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

