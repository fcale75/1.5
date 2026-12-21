import ACSP.CompactCoefficientField
import Mathlib.Topology.Algebra.Valued.LocallyCompact

/-! # Integral descent in the given basis -/
namespace ACSP.Hecke
open Topology Matrix OddDivision
noncomputable section
variable {K L : Type} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
    [IsUltrametricDist L] {E : IntermediateField K L}
    {G : Type} [Group G] [TopologicalSpace G]
    {n : Type} [Fintype n] [DecidableEq n]

open scoped NormedField NNReal in
theorem order_dvr (E : IntermediateField K L) [FiniteDimensional K E] [ProperSpace K] :
    IsDiscreteValuationRing (order E) := by
  have nontriv : (Valued.v : Valuation E ℝ≥0).IsNontrivial := by
    rw [Valuation.isNontrivial_iff_exists_lt_one]
    obtain ⟨x,h,l⟩ := NormedField.exists_norm_lt_one K
    refine ⟨algebraMap K E x,(map_ne_zero_iff _ (algebraMap K E).injective).mpr (norm_pos_iff.mp h),?_⟩
    change ‖algebraMap K E x‖ < 1
    rwa [norm_algebraMap']
  have cp : CompactSpace (Valued.integer E) := by
    have : ProperSpace E := FiniteDimensional.proper K E
    apply isCompact_iff_compactSpace.mp
    have eq : (Valued.integer E : Set E) = Metric.closedBall 0 1 := by
      ext x
      rw [Metric.mem_closedBall,dist_zero_right]
      rfl
    rw [eq]
    exact isCompact_closedBall _ _
  have eq : order E = Valued.integer E := by ext; rfl
  rw [eq]
  exact Valued.integer.isDiscreteValuationRing_of_compactSpace

def orderMap (E : IntermediateField K L) : order E →+* order L :=
  (E.val.toRingHom.comp (order E).subtype).codRestrict (order L) fun x => x.property

theorem orderMap_inj (E : IntermediateField K L) : Function.Injective (orderMap E) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : order L => z.val) h))

variable (ρ : G →* GL n (order L)) (mem : ∀ g i j, ((ρ g).val i j).val ∈ E)

def overOrder (mem : ∀ g i j, ((ρ g).val i j).val ∈ E) : G →* GL n (order E) := by
  let f (g : G) : Matrix n n (order E) :=
    Matrix.of fun i j => ⟨⟨_,mem g i j⟩,((ρ g).val i j).property⟩
  have eq (g : G) : (orderMap E).mapMatrix (f g) = (ρ g).val := rfl
  let h : G →* Matrix n n (order E) := {
    toFun := f
    map_one' := by
      apply Matrix.ext
      intro i j
      apply orderMap_inj E
      change (orderMap E).mapMatrix (f 1) i j = (orderMap E).mapMatrix (1 : Matrix n n (order E)) i j
      rw [eq,map_one,map_one,Units.val_one]
    map_mul' := by
      intro g l
      apply Matrix.ext
      intro i j
      apply orderMap_inj E
      change (orderMap E).mapMatrix (f (g*l)) i j = (orderMap E).mapMatrix (f g * f l) i j
      rw [eq,map_mul,map_mul,eq,eq,Units.val_mul] }
  exact h.toHomUnits

omit [TopologicalSpace G] in
theorem overOrder_eq (g : G) :
    (overOrder ρ mem g).val.map (orderMap E) = (ρ g).val := rfl

theorem overOrder_cont (cont : ∀ i j, Continuous (fun g => (ρ g).val i j)) (i j : n) :
    Continuous (fun g => (overOrder ρ mem g).val i j) := by
  apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
  apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
  have h : Continuous (fun g => ((ρ g).val i j).val) := continuous_subtype_val.comp (cont i j)
  exact h

end
end ACSP.Hecke
