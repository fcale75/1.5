import ACSP.ParityReduction

/-!
# Moving a nonconstant function by one auxiliary copy of SL₂

The local group above two and the auxiliary group commute. At
every other testing prime both commute with the line action.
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

variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (c : Integral B v)

theorem strong_second :
    Dense {x : P.norms.ν.ker | ∃ γ ∈ J.points.normOne.range, ∃ g,
      x = γ * secondLine c d J g} := by
  let p := secondGL c d J
  have strong : p.strong J.points := by
    intro g hg one
    refine (J.strong_away p).closure p.toPlace g ?_ one
    intro w
    rw [MonoidHom.mem_ker,← P.norms.at_place,MonoidHom.mem_ker.mp hg,map_one]
  exact (p.strong_approximation (second_SL c d J) J.points strong).strong

theorem line_commutes (R : ReductionAtTwo B r) (ne : v ≠ r) (g : SL Kᵥ) (k : R.K) :
    Commute (secondLine c d J g) (R.incl J k) := by
  apply Subtype.ext
  change Commute (secondLine c d J g).val (R.incl J k).val
  rw [← second_SL]
  exact (secondGL c d J).factor.apart _ _
    (by
      change (secondGL c d J).chart.symm
        ((L.factor v).proj ((L.factor r).incl (R.localInclusion J k))) = _
      rw [L.disjoint ne]
      exact map_one (secondGL c d J).chart.symm)

theorem lines_commute {w : Pl} (a : Integral B w) (ne : v ≠ w)
    (g : SL Kᵥ) (k : SL (w.adicCompletion F)) :
    Commute (secondLine c d J g) (secondLine a d J k) := by
  apply Subtype.ext
  change Commute (secondLine c d J g).val (secondLine a d J k).val
  rw [← second_SL,← second_SL]
  exact (secondGL c d J).factor.apart _ _
    ((secondGL c d J).toPlace.disjoint (secondGL a d J).toPlace ne _)

def parityBalls (S : Set Pl) (good : ∀ q : S, regularAt B q.val) (q : S) :=
  secondBall (good q).2.some d J (good q).1

theorem parity_commute (R : ReductionAtTwo B r)
    (S : Set Pl) (good : ∀ q : S, regularAt B q.val) :
    ∀ᶠ q : S in cofinite, (∀ g l, Commute ((parityBalls J d S good q).i l)
      (secondLine c d J g)) ∧ (∀ k l, Commute ((parityBalls J d S good q).i l) (R.incl J k)) := by
  filter_upwards [(Counting.cofinite_restrict S).eventually (eventually_cofinite_ne v),
    (Counting.cofinite_restrict S).eventually (eventually_cofinite_ne r)] with q nv nr
  unfold parityBalls secondBall
  rw [(local_ball (good q).2.some d J (good q).1).choose_spec.2.1]
  exact ⟨fun g l => lines_commute J d _ c nv l g,fun k l => line_commutes J d _ R nr l k⟩

theorem auxiliary_integral (B : QuaternionModel F D) (r : Pl) :
    ∃ v : Pl, v ≠ r ∧ Nonempty (Integral B v) := by
  have := Counting.infinite_primes F
  exact ((eventually_cofinite_ne r).and (splittings B)).exists

end FiniteIsometries
end
end ACSP.Arithmetic

