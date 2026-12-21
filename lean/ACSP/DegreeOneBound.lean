import ACSP.LocalSymplecticBound

/-! # A metaplectic upper bound using only places of degree one -/
namespace ACSP.Arithmetic
open Kernel Filter
noncomputable section

/-- Triviality of the metaplectic kernel with the factor at v omitted. -/
def TrivialAway {ι R : Type} [Group R] {N : LocalGroups ι} (ρ : R →* N.H) (v : ι) : Prop :=
  letI := (N.factor v).normal
  Subsingleton (MeasurableMeta ((QuotientGroup.mk' (N.factor v).incl.range).comp ρ))

namespace FiniteIsometries
open Topology Filter Hermitian Hermitian.QuaternionModel Kernel NumberField IsDedekindDomain
open AtOdd Sp
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

set_option maxHeartbeats 900000 in
theorem degree_one_bound [IsTotallyReal F] [Nonempty I]
    (away : ∀ᶠ v : Pl in cofinite, AtOdd.degreeOne v → TrivialAway (diagonal B d) v) :
    Nat.card (MeasurableMeta (diagonal B d)) ∣ 2 := by
  obtain ⟨b,localBound⟩ := Sp.RankOne.symplectic_bound I
  apply FiniteIdeles.degree_one_divisor (F := F)
  filter_upwards [splittings B,Counting.avoids_almost (F := F) (Set.finite_Iic b),away]
    with v chart gt triv
  intro hv
  obtain ⟨hp,f,ct,ci⟩ := hv.2.2.1
  let e : GroupSp I ℚ_[below v] ≃ₜ* (groups B d).G v :=
    (Sp.fieldTransport I f.symm ci ct).trans (chart.some.chart d 1)
  have : Group.IsPerfect (GroupSp I ℚ_[below v]) := Sp.perfect
  rw [norm_prime,hv.2.1,pow_one]
  have : Group.IsPerfect ((groups B d).G v) :=
    Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective
  let N := groups B d
  have := (N.factor v).normal
  have inj := toLocal_injective (diagonal B d) (N.factor v) (N.inclusion v) (N.projection v) (triv hv)
  exact (AddSubgroup.card_dvd_of_injective _ inj).trans
    ((local_dvd e).trans (localBound _ (lt_of_not_ge gt)))

end FiniteIsometries
end
end ACSP.Arithmetic
