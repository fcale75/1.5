import ACSP.InvariantLocalOrder
import ACSP.LocalSymplecticBound
import ACSP.AdelicCountable
import ACSP.ChangeInvertedLevel
import ACSP.TrivialAbelian
import ACSP.CharacterCoordinates

/-! # The bound two from the congruence theorem after inversion

Restriction at a degree-one place over p bounds the order of the
invariant character group by a divisor of p-1. Intersecting these
divisibilities over the totally real field gives the bound two.
-/
namespace ACSP.Arithmetic
open Kernel Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
namespace FiniteIsometries
open Topology Filter Hermitian Hermitian.QuaternionModel Kernel NumberField IsDedekindDomain
open AtOdd Sp
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

set_option maxHeartbeats 900000 in
theorem invariant_bound [IsTotallyReal F] [Nonempty I]
    (U : OpenSubgroup (groups B d).H) (cp : IsCompact (U : Set (groups B d).H))
    (dense : DenseRange (diagonal B d))
    (higher : ∀ v, InvertedAt (diagonal B d) v) :
    (circleCharacters (GroupOf (diagonal B d) U) (p (diagonal B d) U).ker).ncard ∣ 2 := by
  have := second B d U cp
  obtain ⟨b,localBound⟩ := Sp.RankOne.symplectic_bound I
  apply FiniteIdeles.degree_one_divisor (F := F)
  filter_upwards [splittings B,Counting.avoids_almost (F := F) (Set.finite_Iic b)]
    with v chart gt
  intro hv
  obtain ⟨hp,f,ct,ci⟩ := hv.2.2.1
  let e : GroupSp I ℚ_[below v] ≃ₜ* (groups B d).G v :=
    (Sp.fieldTransport I f.symm ci ct).trans (chart.some.chart d 1)
  have : Group.IsPerfect (GroupSp I ℚ_[below v]) := Sp.perfect
  rw [norm_prime,hv.2.1,pow_one]
  have : Group.IsPerfect ((groups B d).G v) :=
    Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective
  let N := groups B d
  have k : IsCompact (N.K v : Set (N.G v)) := isCompact_iff_compactSpace.mpr (N.compact v)
  have := k.locallyCompactSpace_of_mem_nhds_of_group ((N.K v).isOpen.mem_nhds (N.K v).one_mem)
  exact (invariant_dvd_local (diagonal B d) U (N.factor v) cp dense
    ((higher v).level U) (N.inclusion v) (N.projection v)).trans
      ((local_dvd e).trans (localBound _ (lt_of_not_ge gt)))

end FiniteIsometries
end
end ACSP.Arithmetic
