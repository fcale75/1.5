import ACSP.ParityAdeles
import ACSP.QuadraticIntegers
import ACSP.ReductionSplit
import ACSP.ReductionDivisionNear

/-!
# The two local comparisons at the completion

Use the same embedding, residue degree and Galois group in the
finite flat comparison and in the division algebra comparison.
In the latter case a local norm unit has a preimage by the norm
theorem. The choice of its square class is made inside the proof.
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

local notation "Oᵣ" => r.adicCompletionIntegers F
local notation "Ωᵣ" => AlgebraicClosure (r.adicCompletion F)


def integralGalois (r : Pl) : Galois (r.adicCompletion F) →*
    (AlgebraicClosure (r.adicCompletion F) ≃ₐ[r.adicCompletionIntegers F]
      AlgebraicClosure (r.adicCompletion F)) :=
  AlgEquiv.restrictScalarsHom _

theorem quadratic_order (r : Pl) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (r.adicCompletionIntegers F) A)
      (_ : IsDomain A) (_ : IsDiscreteValuationRing A),
      Nonempty (RootOrder A (integralGalois r) (r.asIdeal.inertiaDeg ℤ)) := by
  have := FiniteIdeles.local_compact r
  exact LocalHamilton.root_order (r.adicCompletionIntegers F) (r.adicCompletion F)
    (AlgebraicClosure (r.adicCompletion F)) _

theorem integer_rings_at (r : Pl) : IntegerRings (integralGalois r) := by
  have := FiniteIdeles.local_compact r
  exact TwoLines.integer_rings (r.adicCompletionIntegers F) (r.adicCompletion F)
    (AlgebraicClosure (r.adicCompletion F))

def artinAt (B : QuaternionModel F D) (C : FiniteIdeles.Reciprocity F) (r : Pl) : Prop :=
  ∀ (β : Dˣ) (ε : TwoLines.Quadratic (Galois F)),
    RootCharacter ε (radicand B (r.asIdeal.inertiaDeg ℤ) β) → IsLocallyConstant ε →
    ∀ S : Set Pl, S.Finite → ∀ t ∈ S, below t ≠ 2 → Balls.DegreeOneAt t (below t) →
    (∀ q ∈ S, q ≠ t → below q ≠ below t) →
    ∀ (split : ∀ g, ε (C.decomposition t g) = 1) (atR : ∀ g, ε (C.decomposition r g) = 1),
      WildBound (Coeff 2) (TwoLines.outside C.inertia S) (localWild C t) split atR

def unitPoint (B : QuaternionModel F D) (r : Pl) : Set (B.completed r) :=
  {x | ∃ u : (r.adicCompletionIntegers F)ˣ,
    FiniteQuaternions.reduced B r x = (r.adicCompletionIntegers F).subtype u.val}

theorem unitPoint_onto (norm : B.NormTheorem) (r : Pl) (u : (r.adicCompletionIntegers F)ˣ) :
    ∃ x ∈ unitPoint B r,
      FiniteQuaternions.reduced B r x = (r.adicCompletionIntegers F).subtype u.val := by
  obtain ⟨z,hz⟩ := FiniteQuaternions.onto B r norm
    (Units.map (r.adicCompletionIntegers F).subtype.toMonoidHom u)
  exact ⟨z.val,⟨u,congrArg Units.val hz⟩,congrArg Units.val hz⟩

theorem unitPoint_norm {x : Dᵣ} (h : x ∈ unitPoint B r) :
    ‖FiniteQuaternions.reduced B r x‖ = 1 := by
  obtain ⟨u,hu⟩ := h
  rw [hu]
  have e := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
  exact le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr u.val.property)
    (le_of_not_gt (fun h => (Valued.toNormedField.norm_lt_one_iff.mp h).ne e))

theorem unitPoint_ne {x : Dᵣ} (h : x ∈ unitPoint B r) : FiniteQuaternions.reduced B r x ≠ 0 := by
  obtain ⟨u,hu⟩ := h
  rw [hu]
  exact (Units.map (Oᵣ).subtype.toMonoidHom u).ne_zero

variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) (R : ReductionAtTwo B r)
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

def comparisons (r : Pl) (two : (2 : 𝓞 F) ∈ r.asIdeal) : Prop :=
  (∃ ns : ¬ B.divisionAt r,
    LevelComparison J d S good C (SplitReduction.atSplit two ns)
      (HasModel (integralGalois r) (C.decomposition r))) ∨
  (∃ dv : B.divisionAt r, artinAt B C r ∧
    LevelComparison J d S good C (DivisionReduction.atDivision dv two)
      (TwoLines.TraceZero (C.decomposition r)))

end FiniteIsometries
end
end ACSP.Arithmetic
