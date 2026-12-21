import ACSP.OddLatticeBounds
import ACSP.OddLatticeQuotient

/-! # Transporting the odd Tate lattices of the original power of the elliptic curve -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I : Type} [Field F] [NumberField F]
    (v : OddPlace F)
open HamiltonCurve
open scoped Classical
variable {k J X : Type} [Field k] [CharP k 2] [AddCommGroup X]


/-- A vector has finite support, even among places over varying rational primes. -/
abbrev OddVectors (F I : Type) [Field F] [NumberField F] :=
  Π₀ v : OddPlace F, Vec I (FieldAt v)

def allIntegral (F I : Type) [Field F] [NumberField F] : AddSubgroup (OddVectors F I) where
  carrier := {x | ∀ v, x v ∈ standardGroup v}
  zero_mem' := fun v => (standardGroup v).zero_mem
  add_mem' hx hy := fun v => (standardGroup v).add_mem (hx v) (hy v)
  neg_mem' hx := fun v => (standardGroup v).neg_mem (hx v)

/-- Tate coordinates before changing the lattice. The kernel at each
place is an arbitrary compact open lattice, standard almost everywhere. -/
structure TatePower (F I k J : Type) [Field F] [NumberField F] [Field k] [CharP k 2] where
  q : OddVectors F I →+ (J → Points k)
  old : ∀ v : OddPlace F, AddSubgroup (Vec I (FieldAt v))
  ker : ∀ x, q x = 0 ↔ ∀ v, x v ∈ old v
  cp : ∀ v, IsCompact (old v : Set (Vec I (FieldAt v)))
  op : ∀ v, IsOpen (old v : Set (Vec I (FieldAt v)))
  almost : ∀ᶠ v in cofinite, old v = standardGroup v
  onto : ∀ n : ℕ, Odd n → ∀ x, n • x = 0 → x ∈ q.range
  finite : ∀ n : ℕ, Odd n → {x : J → Points k | n • x = 0}.Finite

namespace TatePower
variable (B : TatePower F I k J) [Fintype I]

theorem bounds :
    ∃ n, CommensurableAtOdd B.q (allIntegral F I) n := by
  let S := {v : OddPlace F | B.old v ≠ standardGroup v}
  have fin : S.Finite := eventually_cofinite.mp B.almost
  have at_v (v : OddPlace F) : ∀ᶠ j : OddIndex in atTop,
      (∀ x ∈ B.old v, j.n • x ∈ standardGroup v) ∧
      (∀ x ∈ standardGroup v, j.n • x ∈ B.old v) :=
    (eventually_inside v _ (standard_open v) _ (B.cp v)).and
      (eventually_inside v _ (B.op v) _ (standard_compact v))
  obtain ⟨j,hj⟩ := ((eventually_all_finite fin).mpr (fun v _ => at_v v)).exists
  refine ⟨j.n,j.odd,?_,?_⟩
  · intro x hx v
    have h := (B.ker _).mp hx v
    by_cases m : v ∈ S
    · exact (hj v m).1 _ h
    exact (standardGroup v).nsmul_mem ((not_ne_iff.mp m : B.old v = standardGroup v) ▸ h) _
  · intro x hx
    apply (B.ker _).mpr
    intro v
    by_cases m : v ∈ S
    · exact (hj v m).2 _ (hx v)
    rw [show B.old v = standardGroup v from not_ne_iff.mp m,DFinsupp.nsmul_apply]
    exact (standardGroup v).nsmul_mem (hx v) _

def index : ℕ := B.bounds.choose

def subgroup : AddSubgroup (J → Points k) := changeKernel B.q (allIntegral F I) B.index

theorem finite_subgroup : (B.subgroup : Set (J → Points k)).Finite :=
  B.bounds.choose_spec.finite B.finite

end TatePower


end
end ACSP.Arithmetic.HamiltonSplit

