import ACSP.ParityFrobenius
import ACSP.ParityLimit

/-!
# The classical comparison at specified levels

The only levels under consideration have the full unit group at r,
a specified principal subgroup at each prescribed prime, and the usual
unit group off a given finite exceptional set. The prime choices and
the spaces of functions used for the twist do not enter the input.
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

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}


def away (S E : Set Pl) := {q : S | q.val ∉ E}

def chosen (reg : ∀ q : A, regularAt B q.val) (q : A) :
    Balls.OddPlace P.norms.ν.ker (Coeff 2) J.points.normOne.range :=
  place J d (reg q).2.some (reg q).1

def atBox (E : Set Pl) (reg : ∀ q : A, regularAt B q.val)
    (m : A → ℕ) (t : A) (Y : L.Box) : Prop :=
  Nonempty (Balls.Forms (Y := fun q : A => Galois (q.val.adicCompletion F))
    (P := fun q : away S E => q.val.val.adicCompletion F)
    P.norms.ν.ker.subtype J.points.scalar J.points.diagonal.range J.points.normOne.range
    Y.level.toSubgroup (chosen J d reg) t m
    (fun q : away S E => C.frob q.val.val) (fun q => parityBalls J d S good q.val)
    (TwoLines.outside C.inertia E) (fun q => C.decomposition q.val)
    (fun q => localWild C q.val) M)

def ClassicalInput : Prop :=
  ∀ (E A : Set Pl), E.Finite → r ∈ E → A ⊆ E → r ∉ A →
    ∀ (reg : ∀ q : A, regularAt B q.val), (∀ q : A, degreeOne q.val) →
    ∀ (m : A → ℕ) (t : A) (Y : L.Box), Y.U r = U.U →
    (∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q)) →
    (∀ w ∉ E, Y.U w = L.K w ∧ regularAt B w ∧ ∀ b : Integral B w, standardAt J d b) →
    atBox J d S good C M E reg m t Y

abbrev Choices (E G : Set Pl) (ε : TwoLines.Quadratic (Galois F)) :=
  Balls.ChoiceOfPlaces (M := fun w : Pl => (w.adicCompletion F)ˣ)
    E G below ε C.decomposition (fun w => (component w).comp (data F).δ)

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

