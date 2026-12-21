import ACSP.HamiltonTatePower
import ACSP.OddTranslations

/-! # Odd torsion on the power from the bound on one elliptic curve -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
open HamiltonCurve
open scoped Classical
variable {k : Type} [Field k] [CharP k 2]


/-- The only torsion count used is the upper bound on a single curve. -/
structure TorsionBound (k : Type) [Field k] : Prop where
  finite : ∀ j : OddIndex, Finite {x : Points k // j.n • x = 0}
  upper : ∀ j : OddIndex, Nat.card {x : Points k // j.n • x = 0} ≤ j.n^2

namespace Residues
variable (j : OddIndex)

def fractions (x : Vec I (RingAt F j)) : OddVectors F I :=
  DFinsupp.mk (finite_places j F).choose fun v => vector j x v.val

omit [Fintype I] in
theorem killed (x : Vec I (RingAt F j)) :
    j.n • fractions j x ∈ allIntegral F I := by
  intro v
  rw [DFinsupp.nsmul_apply,fractions,DFinsupp.mk_apply]
  split
  · exact domain j x v
  · rw [smul_zero]; exact (standardGroup v).zero_mem

omit [Fintype I] in
theorem distinguish (x y : Vec I (RingAt F j))
    (h : fractions j x - fractions j y ∈ allIntegral F I) : x = y := by
  funext i
  apply recover
  intro v hv
  have a := h v
  rw [DFinsupp.sub_apply,fractions,fractions,DFinsupp.mk_of_mem ((finite_places j F).choose_spec v hv),
    DFinsupp.mk_of_mem ((finite_places j F).choose_spec v hv)] at a
  exact a i

end Residues


end
end ACSP.Arithmetic.HamiltonSplit

