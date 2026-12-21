import ACSP.CentralStabilizer
import ACSP.SplitDefinite

/-!
# Unitary comparison from centrality after inversion

At the three auxiliary primes use the fixed vector criterion directly.
Keep the simultaneous projection at a further split place for the
restriction to the definite line in characteristic two.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M} {U : OpenSubgroup M.H}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace AmbientPlane.LocalActions

namespace CentralComparison
variable {Q : Y.LocalActions} {A : AuxiliaryPrimes B ℓ}

structure Data (Q : Y.LocalActions) (U : OpenSubgroup M.H) (A : AuxiliaryPrimes B ℓ) : Prop where
  strong : Q.SplitStrong
  fixed : ∀ v, Y.CentralAt U v
  cohomology : Q.comparison A

variable (h : Data Q U A)

set_option maxHeartbeats 950000 in
def Data.data : UnitaryData (Q.splitFactors A)
    ((Q.chart A.x).auxiliary (h.fixed A.x.prime)) ℓ := by
  let S := insert A.x.prime (Set.range fun i => (A.v i).prime)
  have fin : S.Finite := (Set.finite_range _).insert _
  let _ : Finite S := fin.to_subtype
  let _ : Nonempty S := ⟨⟨A.x.prime,Set.mem_insert _ _⟩⟩
  exact {
    projection := (Q.matrices S).projection
    splitCt := fun i => (Q.split S (x := A.v i) (Or.inr ⟨i,rfl⟩)).continuous
    auxCt := (Q.split S (x := A.x) (Set.mem_insert _ _)).continuous
    split := fun z i => h.strong.special z (A.v i)
    aux := fun z => h.strong.special z A.x
    cohomology := h.cohomology }

set_option maxHeartbeats 1000000 in
def Data.setup : UnitarySetup Y.diagonal U ℓ where
  t := A.t
  m := A.m
  n := A.n
  large := A.large
  ne := A.ne
  v := A.v
  w := A.w
  x := A.x
  S := Q.splitFactors A
  a := (Q.chart A.w).auxiliary (h.fixed A.w.prime)
  b := (Q.chart A.x).auxiliary (h.fixed A.x.prime)
  away i := (Q.chart (A.v i)).place.disjoint (Q.chart A.w).place
    (EmbeddingPrime.disjoint _ _ A.tm.ne)
  central i := by
    change Centrality _ _ (Q.chart (A.v i)).place.factor.incl.range
    rw [(Q.chart (A.v i)).place.range]
    exact h.fixed (A.v i).prime
  params := A.params
  unitary := data h

variable {P : Type} [NontriviallyNormedField P]

set_option maxHeartbeats 1200000 in
def Data.position (v : M.Place (GroupSp (Fin 3) P)) (away : v.v ≠ A.w.prime) :
    TwoPrimePosition (h.setup) v.factor := by
  let S := insert v.v (insert A.x.prime (Set.range fun i => (A.v i).prime))
  have fin : S.Finite := ((Set.finite_range _).insert _).insert _
  let _ : Finite S := fin.to_subtype
  let _ : Nonempty S := ⟨⟨v.v,Set.mem_insert _ _⟩⟩
  let Z := Q.matrices S
  have mem (s : Pl) (hs : s ∈ S) : s ∈ Set.range Z.index := ⟨(⟨s,hs⟩ : S),rfl⟩
  refine {
    inside := h.strong.coordinate A.x
    away := v.disjoint (Q.chart A.w).place away
    projection := fun _ => Z.projection
    first := fun i => Z.split_kernel (Q.chart (A.v i)) (mem _ (Or.inr (Or.inr ⟨i,rfl⟩)))
    second := ?_
    aux := fun _ => Z.part_kernel (Q.chart A.x) (mem _ (Or.inr (Set.mem_insert _ _))) }
  intro _ g hg
  change v.chart.symm ((M.factor v.v).proj g) = 1
  rw [MonoidHom.mem_ker.mp (Z.kernel (mem _ (Set.mem_insert _ _)) hg),map_one]

variable [IsTotallyReal F]

theorem choose (hd : B.definite) (strong : Q.SplitStrong) (surf : Q.Surfaces)
    (fixed : ∀ v, Y.CentralAt U v) (ℓ : ℕ) [Fact ℓ.Prime] (bound : ℕ) :
    ∃ A : AuxiliaryPrimes B ℓ, bound < A.t ∧ Data Q U A := by
  obtain ⟨b,coh⟩ := surf ℓ
  obtain ⟨A,ha⟩ := AuxiliaryPrimes.above B ℓ (max bound b)
  obtain ⟨gt,large⟩ := max_lt_iff.mp ha
  exact ⟨A,gt,strong,fixed,Q.comparison_of_surfaces A hd
    (coh A.t large A.large A.ne A.st A.v A.field)⟩

end CentralComparison
end AmbientPlane.LocalActions
end
end ACSP.Arithmetic
