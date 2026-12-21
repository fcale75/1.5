import ACSP.CurveLocalResidue
import ACSP.CurvePowerCount

/-! # Separating places in a sum of torsion points -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
open HamiltonCurve
open scoped Classical
variable {k : Type} [Field k] [CharP k 2]

open Residues
variable {X : Type} [AddCommGroup X]


/-- At different places above the same prime it is the action of the
ring of integers that separates their contributions. -/
structure OddFamily (F I X : Type) [Field F] [NumberField F] [AddCommGroup X] where
  localPoint : ∀ v : OddPlace F, Vec I (FieldAt v) →+ X
  integral : ∀ (v : OddPlace F) y, localPoint v y = 0 ↔ y ∈ standardGroup v
  respects : ∀ a : 𝓞 F, ∃ f : X →+ X,
    ∀ (v : OddPlace F) y, f (localPoint v y) = localPoint v (embed v a • y)

namespace OddFamily
variable (A : OddFamily F I X)

def point : OddVectors F I →+ X := DFinsupp.sumAddHom A.localPoint

omit [Fintype I] in
theorem single (v : OddPlace F) (y : Vec I (FieldAt v)) :
    A.point (DFinsupp.single v y) = A.localPoint v y :=
  DFinsupp.sumAddHom_single A.localPoint v y

theorem kernel (x : OddVectors F I) :
    A.point x = 0 ↔ x ∈ allIntegral F I := by
  change DFinsupp.sumAddHom A.localPoint x = 0 ↔ _
  rw [DFinsupp.sumAddHom_apply,DFinsupp.sum]
  constructor
  · intro h v
    by_cases hv : v ∈ x.support
    · obtain ⟨a,ha⟩ := separate_place v x.support x
      obtain ⟨f,hf⟩ := A.respects a
      have e (t : OddPlace F) (ht : t ∈ x.support) :
          f (A.localPoint t (x t)) = if t = v then A.localPoint t (x t) else 0 := by
        have z := (A.integral _ _).mpr (ha t ht)
        rw [map_sub,sub_smul,map_sub,sub_eq_zero] at z
        rw [hf,z]
        split <;> simp
      have hz := congrArg f h
      rw [map_sum,map_zero,Finset.sum_congr rfl e] at hz
      apply (A.integral v _).mp
      simpa [hv] using hz
    rw [DFinsupp.notMem_support_iff.mp hv]
    exact (standardGroup v).zero_mem
  · intro h
    exact Finset.sum_eq_zero fun t _ => (A.integral t _).mpr (h t)

end OddFamily


end
end ACSP.Arithmetic.HamiltonSplit

