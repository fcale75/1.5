import ACSP.AlbertFiveEquivalence
import ACSP.RealQuaternionUnits
import ACSP.RealAlbertPaths
import ACSP.LocalAlbert

/-! # The real pointwise stabilizer is a product of two 3-spheres -/
namespace ACSP.Cayley.Double.Corner.Local
open Matrix Hermitian Module Topology Arithmetic.RealIsometries
open scoped Matrix Matrix.Norms.Elementwise LocalAlbert
noncomputable section
attribute [local instance] LocalAlbert.group

variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    [FiniteDimensional ℝ D] [ContinuousStar D] (B : QuaternionModel ℝ D)
    (d : ℝˣ)

omit [FiniteDimensional ℝ D] in
theorem continuous_unitDiagonal : Continuous (unitDiagonal B d) := by
  apply (column_topology (D := D) d).continuous_iff.mpr
  simp only [Function.comp_def,unitDiagonal_val]
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

variable {O : Type} [NormedEntries O] [NormedSpace ℝ O] [StarRing O]
    [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [FiniteDimensional ℝ O]
    [Nontrivial O] (C : Coordinates ℝ D O) (M : Composition ℝ O) (S : ScalarStar ℝ O)
    (ha : B.a < 0) (hb : B.b < 0) (nc : C.c ≠ 0)
local notation "G" => automorphisms (weights d) S

include M ha hb nc in
def fiveHomeo : unitPair D ≃ₜ fixesFive C d S := by
  have : CompactSpace {a : D // star a * a = 1} := unit_compact B ha hb
  have : T2Space G := (LocalAlbert.endomorphism_embedding d S).t2Space
  let f := Equiv.ofBijective (unitAction C B d S)
    ⟨unitAction_injective C B,unitAction_surjective C B M ha.ne hb.ne nc⟩
  have ct : Continuous f :=
    ((C.continuous_subgroup B d S LocalAlbert.induced).comp
      (continuous_unitDiagonal B d)).subtype_mk _
  exact ct.homeoOfEquivCompactToT2

include M ha hb nc in
theorem five_simply : SimplyConnectedSpace (fixesFive C d S) := by
  have : SimplyConnectedSpace {a : D // star a * a = 1} := unit_simply B ha hb
  have : SimplyConnectedSpace (unitPair D) := TwoCharts.simply_prod
  exact (fiveHomeo B d C M S ha hb nc).symm.toHomotopyEquiv.simplyConnectedSpace

end
end ACSP.Cayley.Double.Corner.Local
