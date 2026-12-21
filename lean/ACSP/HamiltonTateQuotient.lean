import ACSP.HamiltonTatePower
import ACSP.HamiltonOddTests

/-! # The quotient on points and its torsion in the new coordinates -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I : Type} [Field F] [NumberField F]
    (v : OddPlace F)
open HamiltonCurve
open scoped Classical
variable {k J X : Type} [Field k] [CharP k 2] [AddCommGroup X]

variable [Fintype I] {B : TatePower F I k J}


/-- On geometric points the quotient morphism is surjective with this kernel. -/
structure TateQuotient (B : TatePower F I k J) (X : Type) [AddCommGroup X] where
  φ : (J → Points k) →+ X
  onto : Function.Surjective φ
  ker : φ.ker = B.subgroup

def TatePower.quotient (B : TatePower F I k J) :
    TateQuotient B ((J → Points k) ⧸ B.subgroup) where
  φ := QuotientAddGroup.mk' _
  onto := QuotientAddGroup.mk'_surjective _
  ker := QuotientAddGroup.ker_mk' _

namespace TateQuotient
variable (D₀ : TateQuotient B X)

def isogeny : OddIsogeny k J X where
  toPower := (B.bounds.choose_spec.return_map D₀.ker D₀.onto).choose
  fromPower := D₀.φ
  degree := B.index * B.index
  odd := B.bounds.choose_spec.odd.mul B.bounds.choose_spec.odd
  composite := (B.bounds.choose_spec.return_map D₀.ker D₀.onto).choose_spec

def total : OddVectors F I →+ X :=
  CommensurableAtOdd.transported B.q B.index D₀.φ

theorem ker_total (x : OddVectors F I) :
    D₀.total x = 0 ↔ ∀ v, x v ∈ standardGroup v :=
  B.bounds.choose_spec.kernel D₀.ker x

def component (v : OddPlace F) : Vec I (FieldAt v) →+ X :=
  D₀.total.comp (DFinsupp.singleAddHom (fun w : OddPlace F => Vec I (FieldAt w)) v)

theorem component_zero (v : OddPlace F) (m : Vec I (FieldAt v)) :
    D₀.component v m = 0 ↔ m ∈ Sp.Parameter.lattice (ringAt v) := by
  change D₀.total (DFinsupp.single v m) = 0 ↔ _
  rw [D₀.ker_total]
  constructor
  · intro h
    have a := h v
    rwa [DFinsupp.single_eq_same] at a
  · intro h w
    by_cases e : w = v
    · subst w
      rw [DFinsupp.single_eq_same]
      exact h
    rw [DFinsupp.single_eq_of_ne e]
    exact (standardGroup w).zero_mem

theorem decompose (n : ℕ) (hn : Odd n) (x : X) (hx : n • x = 0) :
    ∃ (s : Finset (OddPlace F)) (y : ∀ v : OddPlace F, Vec I (FieldAt v)),
      (∀ v ∈ s, n • y v ∈ Sp.Parameter.lattice (ringAt v)) ∧ x = ∑ v ∈ s, D₀.component v (y v) := by
  obtain ⟨z,hz⟩ := B.bounds.choose_spec.covers D₀.ker D₀.onto B.onto n hn x hx
  change D₀.total z = x at hz
  refine ⟨z.support,z,?_,?_⟩
  · have h := (D₀.ker_total (n • z)).mp (by rw [map_nsmul,hz,hx])
    exact fun v _ => h v
  · change x = ∑ v ∈ z.support, D₀.total (DFinsupp.single v (z v))
    rw [← map_sum,← hz]
    exact congrArg D₀.total (DFinsupp.sum_single (f := z)).symm

include D₀ in
theorem coordinates {Z : Type} [AddCommGroup Z] [Module k Z] (T : TateLevels F I k Z X)
    (same : T.q = D₀.component) : TorsionCoordinates T := by
  intro p _ odd x hx
  rw [same]
  exact D₀.decompose p odd x hx

end TateQuotient


end
end ACSP.Arithmetic.HamiltonSplit

