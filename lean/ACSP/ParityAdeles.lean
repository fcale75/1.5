import ACSP.ParityComparison

/-!
# The inputs to the parity argument on the actual line

Choose the auxiliary copy of SL₂ only after the place above two.
The admissible neighborhood consists of all elements whose conjugation
preserves the compact subgroup and acts trivially on its reduction.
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
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) (R : ReductionAtTwo B r)
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

namespace ReductionAtTwo

def allowed (R : ReductionAtTwo B r) : Set Dᵣ :=
  {b | ∀ z : (Dᵣ)ˣ, z.val = b → R.normalizes z}

theorem admissible {x : Dᵣ} {β : Dˣ}
    (ok : ACSP.Quadratic.Admissible (B.toLocal (algebraMap F Kᵣ)) (FiniteQuaternions.reduced B r)
      R.allowed x β) :
    R.normalizes (Units.map (B.toLocal (algebraMap F Kᵣ)).toMonoidHom β) :=
  ok.1 _ rfl

variable (c : Integral B v) [Group.IsPerfect (SL (v.adicCompletion F))]

set_option maxHeartbeats 1000000 in
def input (ne : v ≠ r) {T : Counting Pl} (ch : T.Chebotarev C.frob)
    (x : Dᵣ) (near : R.neighborhood x) (nz : FiniteQuaternions.reduced B r x ≠ 0)
    (levels : LevelComparison J d S good C R M) :
    Balls.ParityInput (E := fun q : Pl => q.adicCompletion F) (T.restrict S)
      (parityBalls J d S good) (data F).δ FiniteIdeles.component P.norms.ν.ker.subtype P.norms.ν
      J.points.diagonal.range J.points.normOne.range J.points.scalar (R.withSigns J) R.reduceFirst
      (secondLine c d J) Subtype.val C.frob below C.inertia C.decomposition (localWild C)
      (B.toLocal (algebraMap F Kᵣ)) (FiniteQuaternions.reduced B r) x R.allowed
      (r.asIdeal.inertiaDeg ℤ) (radicand B (r.asIdeal.inertiaDeg ℤ)) (twistBy J) M where
  compact := norm_classes J J.compact_normOne
  cont := R.withSigns_continuous J
  strong := strong_second J d c
  comm g := R.commutes J (line_commutes J d c R ne g)
  away := by
    filter_upwards [parity_commute J d c R S good] with _ h
    exact ⟨h.1,fun a l => R.commutes J (fun k => h.2 k l) a⟩
  onto := R.reduce_onto
  lim := R.reduce_lim
  near := near
  ct := (FiniteQuaternions.reduced_ct B r).continuousAt
  nz := nz
  inj := Subtype.val_injective
  ch := ch.restrict S
  split := (Counting.cofinite_restrict S).eventually (splitNorm_almost B r _)
  act β ok := R.signedAction J β (R.admissible ok)
  coord β _ := parity_coordinates J d S good C β _
  levels β ok := levels β (R.admissible ok)

end ReductionAtTwo

end FiniteIsometries
end
end ACSP.Arithmetic
