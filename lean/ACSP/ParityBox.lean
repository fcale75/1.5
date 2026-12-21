import ACSP.ParityUnits

/-!
# The product level before shrinking at the remaining exceptional primes

Use the chosen maximal compact at r, the principal group of depth
2m+2 at the prescribed primes, and the usual units elsewhere.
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
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (β : Dˣ)
    {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A : Set (HeightOneSpectrum (𝓞 F))}

variable {R : ReductionAtTwo B r} (U : AtReduction J R)
    (reg : ∀ q : A, RegularAt J d β W q.val) (m : A → ℕ)
    {S : Set (HeightOneSpectrum (𝓞 F))}


open scoped Classical in
def factorLevel (w : Pl) : OpenSubgroup (L.G w) :=
  if h : w ∈ A then localLevel J d (reg ⟨w,h⟩).reg.2.some (m ⟨w,h⟩)
  else if e : w = r then e.symm ▸ U.U else L.K w

theorem ordinary (w : Pl) (ha : w ∉ A) (ne : w ≠ r) :
    factorLevel J d β U reg m w = L.K w := by
  rw [factorLevel,dite_eq_right ha,dite_eq_right ne]

def initial (fin : A.Finite) : L.Box where
  U := factorLevel J d β U reg m
  compact w := by
    unfold factorLevel
    split
    · exact compact_local J d _ _
    split
    · subst w
      exact U.cp
    exact isCompact_iff_compactSpace.mpr (L.compact w)
  equal := by
    filter_upwards [fin.compl_mem_cofinite,eventually_cofinite_ne r] with w ha ne
    exact ordinary J d β U reg m w ha ne

variable (fin : A.Finite)

theorem at_two (away : r ∉ A) : (initial J d β U reg m fin).U r = U.U := by
  change factorLevel J d β U reg m r = _
  rw [factorLevel,dite_eq_right away,dite_eq_left rfl]

theorem prescribed (q : A) : (initial J d β U reg m fin).U q.val =
    localLevel J d (reg q).reg.2.some (m q) := by
  change factorLevel J d β U reg m q.val = _
  rw [factorLevel,dite_eq_left q.property]

theorem layer (apart : Disjoint A S) {Y : L.Box}
    (same : ∀ w ∉ S, Y.U w = (initial J d β U reg m fin).U w) (q : A) :
    Balls.PrincipalAt P.norms.ν.ker.subtype J.points.scalar Y.level.toSubgroup
      (places J d β reg q) (m q) (secondGL (reg q).reg.2.some d J).factor.incl :=
  at_level J d _ (reg q).reg.1 (m q) Y
    ((same _ (Set.disjoint_left.mp apart q.property)).trans (prescribed J d β U reg m fin q))

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

