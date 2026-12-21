import ACSP.CompletedResidue
import ACSP.AtTwo
import ACSP.Perpendicular
import ACSP.OddForm
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# The congruence kernel of the quaternionic plane and local invariants

The testing places are the height-one primes of the ring of integers.
Division means that the quaternion algebra over the completion has no
zero divisors. Compute the local degree as inertia degree times
ramification index. The classification of quaternion algebras is an
input. The Hamilton ramification calculation uses the explicit norm.
-/
namespace ACSP.Hermitian.QuaternionModel
open NumberField IsDedekindDomain
open scoped Quaternion
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] (B : QuaternionModel F D)

def divisionAt (v : Balls.Place F) : Prop :=
  NoZeroDivisors (B.Local (algebraMap F (v.adicCompletion F)))

def localDegree (v : Balls.Place F) : ℕ :=
  v.asIdeal.inertiaDeg ℤ * v.asIdeal.ramificationIdx ℤ

def splitAway : Prop :=
  ∀ v : Balls.Place F, (2 : 𝓞 F) ∉ v.asIdeal → ¬ B.divisionAt v

def Hamilton (F D : Type) [Field F] [DivisionRing D] [Algebra F D] : Prop :=
  Nonempty (D ≃ₐ[F] ℍ[F,(-1:F),(-1:F)])

def hamiltonAt (v : Balls.Place F) : Prop :=
  let K := v.adicCompletion F
  NoZeroDivisors ℍ[K,(-1:K),(-1:K)]

structure Invariants : Prop where
  classify : B.definite → (∀ v, B.divisionAt v ↔ hamiltonAt v) → Hamilton F D

theorem Invariants.identify {B : QuaternionModel F D} (data : B.Invariants)
    (hd : B.definite) (odd : B.splitAway)
    (two : ∀ v : Balls.Place F, (2 : 𝓞 F) ∈ v.asIdeal → (B.divisionAt v ↔ Odd (localDegree v))) :
    Hamilton F D := by
  apply data.classify hd
  intro v
  rw [show hamiltonAt v ↔ (2 : 𝓞 F) ∈ v.asIdeal ∧ Odd (localDegree v) from
    LocalHamilton.at_place v]
  by_cases h : (2 : 𝓞 F) ∈ v.asIdeal
  · exact (two v h).trans (and_iff_right h).symm
  · simp only [odd v h,h,false_and]

end
end ACSP.Hermitian.QuaternionModel

namespace ACSP.Arithmetic
open NumberField Hermitian Hermitian.QuaternionModel Sp.Line OddDivision Kernel ClassSet
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D A G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Group A] [Group G] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace G] {B : QuaternionModel F D} {π : A →* G}

def SplitInputs (B : QuaternionModel F D) (π : A →* G) (onto : Function.Surjective π) : Prop :=
  (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 → ∃ a : FirstPlace π ℓ, a.Excludes onto) ∧
  ∃ (a : FirstPlace π 2) (T J : Type) (_ : Group T) (_ : TopologicalSpace T)
    (_ : IsTopologicalGroup T) (P : J → Type) (_ : ∀ r, NontriviallyNormedField (P r))
    (_ : ∀ r, CharZero (P r)) (_ : ∀ r, ProperSpace (P r))
    (_ : ∀ r, TotallyDisconnectedSpace (P r)) (C : Counting J)
    (L : ∀ r, Balls.Local (Coeff 2) T (P r)) (Δ : Subgroup T),
    a.Excludes onto ∧ Nonempty (Perpendicular a onto L Δ) ∧
    CompactClasses Δ ∧ C.Positive Set.univ ∧
    (Balls.HasBall C L Δ → ∀ v : Balls.Place F, (2 : 𝓞 F) ∈ v.asIdeal →
      (B.divisionAt v ↔ Odd (localDegree v)))

variable [CompactSpace π.ker] {onto : Function.Surjective π} {ℓ : ℕ} [Fact ℓ.Prime]

set_option maxHeartbeats 750000 in
theorem SplitInputs.parity (input : SplitInputs B π onto) (op : IsOpenMap π)
    {x : X A π.ker (Coeff ℓ)} (nx : x ≠ 0) :
    ℓ = 2 ∧ ∀ v : Balls.Place F, (2 : 𝓞 F) ∈ v.asIdeal →
      (B.divisionAt v ↔ Odd (localDegree v)) := by
  have eq : ℓ = 2 := by
    by_contra ne
    obtain ⟨a,ex⟩ := input.1 ℓ ne
    exact ne (a.characteristic onto op ex nx)
  subst ℓ
  obtain ⟨a,T,J,_,_,_,P,_,_,_,_,C,L,Δ,ex,⟨b⟩,cp,many,localData⟩ := input.2
  have hb := b.ball op ex cp many nx
  exact ⟨rfl,localData hb⟩

end
end ACSP.Arithmetic
