import ACSP.ParityClassical

/-! # Construction of all levels for one set of chosen primes -/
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


set_option maxHeartbeats 1400000 in
include cl fin hr sp ne ok deg in
theorem definite (reg : ∀ q : X.D, RegularAt J d β W q.val) :
    Nonempty (Balls.DefiniteLevels (E := fun w : Pl => w.adicCompletion F)
      (Y := fun q : X.D => Galois (q.val.adicCompletion F))
      (P := fun q : X.away (Subtype.val : S → Pl) => q.val.val.adicCompletion F)
      P.norms.ν.ker.subtype P.norms.ν J.points.diagonal.range J.points.normOne.range
      (data F).δ J.points.scalar component X.B (R.withSigns J)
      (supported P (insert v X.D)) (places J d β reg) X.t W Z
      (fun q : X.away (Subtype.val : S → Pl) => C.frob q.val.val)
      (fun q => parityBalls J d S good q.val)
      (TwoLines.outside C.inertia X.bad) (fun q => C.decomposition q.val)
      (fun q => localWild C q.val) M) := by
  let T := (E ∪ X.B) \ {r}
  have sub : X.B ⊆ T := by
    intro w hw
    exact ⟨Or.inr hw,fun he => (X.extra hw).2 ((show w = r from he).symm ▸ hr)⟩
  have fs : T.Finite := (fin.union X.finite).sdiff
  have hv : v ∈ T := ⟨Or.inl sp,ne⟩
  have n : r ∉ X.D := Set.disjoint_right.mp X.disj (Or.inl hr)
  have good' (w) (hw : w ∉ T) (_ : w ∉ X.D) (wr : w ≠ r) : UnramifiedAt J d β W Z w :=
    ok w (fun e => hw ⟨Or.inl e,wr⟩)
  refine ⟨{
    kernel := kernel J r
    scalars := scalars J
    norm := normPlaces P X.finite X.tests
    closed := closed P
    bounded := bounded J r
    family := fun m => (initial J d β U reg m X.fin).refinements T
    product := fun m => limiting J d β U reg m X.fin X.B sub fs n hv good'
    classical := ?_ }⟩
  rintro m _ ⟨Y,same,rfl⟩
  have tr : r ∉ T := fun h => h.2 rfl
  refine cl X.bad X.D ((fin.union X.finite).union X.fin) (Or.inl (Or.inl hr))
    (fun _ h => Or.inr h) n (fun q => (reg q).reg)
    (fun q => deg _ (X.sub q.property)) m X.t Y
    ((same _ tr).trans (at_two J d β U reg m X.fin n)) ?_ ?_
  · intro q
    have nq : q.val ∉ T := fun h => Set.disjoint_left.mp X.disj q.property h.1
    exact (same _ nq).trans (prescribed J d β U reg m X.fin q)
  intro w hw
  have nw : w ∉ E := fun h => hw (Or.inl (Or.inl h))
  have a : w ∉ X.D := fun h => hw (Or.inr h)
  have er : w ≠ r := fun e => nw (e.symm ▸ hr)
  have outside : w ∉ T := fun h => hw (Or.inl h.1)
  exact ⟨(same _ outside).trans (ordinary J d β U reg m w a er),
    (ok _ nw).reg.reg,(ok _ nw).reg.full⟩

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

