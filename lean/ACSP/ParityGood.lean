import ACSP.ParityCoordinate

/-! # Good primes for the simultaneous trace argument -/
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


def good_at (q : away S E) : Balls.Good P.norms.ν.ker.subtype J.points.normOne.range
    J.points.diagonal.range (withScalars J.points.scalar Y.level.toSubgroup)
    (reps J d S Y hr un) q (parityBalls J d S good q.val) := by
  let c := (good q.val).2.some
  let X := parityBalls J d S good q.val
  have ei : X.i = secondLine c d J := (local_ball c d J (good q.val).1).choose_spec.2.1
  have eO : X.d.O = (q.val.val.adicCompletionIntegers F).toSubring := second_ring c d J (good q.val).1
  refine ⟨coordinate J d c X ei eO,?_,?_,?_,?_,?_⟩
  · change ClassSet.Approximation _ X.i _ _
    rw [ei]
    exact approximation J d c
  · change Continuous (fun x : q.val.val.adicCompletion F => P.norms.ν.ker.subtype (X.i (n x)))
    rw [ei]
    exact continuous_line J d c
  · intro u hu
    rw [coordinate_ord]
    exact scalar_even J Y _ _ hu
  · intro h hh
    rw [coordinate_ord,rep_value J d S Y hr un q hh]
    rintro ⟨i,hi⟩
    omega
  · intro p hp h hh
    have ne : q.val.val ≠ p.val.val := fun e => hp (Subtype.ext (Subtype.ext e.symm))
    rw [coordinate_ord,rep_other J d S Y hr un p hh ne]
    exact ⟨0, (zero_add (0 : ℤ)).symm⟩

theorem away_commute (q : away S E) {h : L.H} (hh : h ∈ reps J d S Y hr un q)
    (reg : ∀ l : A, regularAt B l.val) (sub : A ⊆ E)
    (t : A) (g : SL (chosen J d reg t).P) :
    Commute h (P.norms.ν.ker.subtype ((chosen J d reg t).i g)) := by
  let c := (reg t).2.some
  change SL (t.val.adicCompletion F) at g
  change Commute h (secondLine c d J g).val
  rw [← second_SL]
  exact rep_apart J d S Y hr un q hh (sub t.property)
    ((secondGL c d J).chart (SpecialLinearGroup.toGL g))

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

