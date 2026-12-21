import ACSP.ParityAuxiliary
import ACSP.ParitySignAction
import ACSP.CompletionGalois

/-!
# The level comparison on the definite adelic quotient

The prime associated with v is its residue characteristic, while
the count of primes uses absolute norm. The Frobenius elements
belong to the decomposition groups of the fixed embeddings.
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

def below (v : Pl) := ringChar ((𝓞 F) ⧸ v.asIdeal)

theorem below_prime (v : Pl) : (below v).Prime :=
  CharP.char_is_prime ((𝓞 F) ⧸ v.asIdeal) _

omit [NumberField F] in
theorem below_mem (v : Pl) : (below v : 𝓞 F) ∈ v.asIdeal := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_natCast]
  exact CharP.cast_eq_zero ((𝓞 F) ⧸ v.asIdeal) (below v)

def localWild (C : FiniteIdeles.Reciprocity F) (v : Pl) :
    Subgroup (Galois (v.adicCompletion F)) :=
  (C.wild v).comap (C.decomposition v)

variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) (R : ReductionAtTwo B r)
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

def LevelComparison : Prop :=
  ∀ β : Dˣ, R.normalizes (Units.map (B.toLocal (algebraMap F Kᵣ)).toMonoidHom β) →
    ∀ W ≤ Balls.functions (Coeff 2) J.points.normOne.range,
    ∀ Z ≤ Balls.functions (Coeff 2) J.points.normOne.range, Balls.Paired (R.withSigns J) W Z →
    (∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun t => w (twistBy J β t)^(2^r.asIdeal.inertiaDeg ℤ : ℕ)) →
    ∀ ε, RootCharacter ε (radicand B (r.asIdeal.inertiaDeg ℤ) β) → IsLocallyConstant ε →
      Nonempty (Balls.TwistLevels (E := fun q : Pl => q.adicCompletion F)
        (radicand B (r.asIdeal.inertiaDeg ℤ) β) ε (data F).δ component
        P.norms.ν.ker.subtype P.norms.ν J.points.diagonal.range J.points.normOne.range
        J.points.scalar (R.withSigns J) W Z (twistBy J β) (r.asIdeal.inertiaDeg ℤ)
        Subtype.val C.frob (parityBalls J d S good) below C.inertia C.decomposition (localWild C) M)

theorem parity_coordinates (β : Dˣ) (f : ℕ) :
    ∀ᶠ q : S in cofinite,
      (∀ y : q.val.adicCompletion F, y ∈ (parityBalls J d S good q).d.O ↔ ‖y‖ ≤ 1) ∧
      C.frob q.val ∈ (C.decomposition q.val).range ∧
      ∃ (E : Balls.Conjugation (parityBalls J d S good q) (twistBy J β))
        (H : LocalEmbedding (C.decomposition q.val) (q.val.adicCompletion F)),
        H.base (radicand B f β).val = -E.multiplier f := by
  refine ((Counting.cofinite_restrict S).eventually (twistMatrix_integral J d β)).mono ?_
  intro q h
  let c := (good q).2.some
  exact ⟨ball_integers J d c (good q).1,C.frob_in_range _,
    ballConjugation J d c (good q).1 β (h c),C.completion q.val,
    ball_radicand J d c (good q).1 β f (h c)⟩

end FiniteIsometries
end
end ACSP.Arithmetic

