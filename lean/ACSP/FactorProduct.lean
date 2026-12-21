import ACSP.AuxiliaryTori
import ACSP.SplitLevel

/-!
# Finite products of direct factors

Use the order of multiplication in the level map. The resulting
homomorphism is continuous, and conjugation on each factor is
conjugation by the corresponding projection.
-/
namespace ACSP.Detection
open Topology Filter
noncomputable section
variable {I L G : Type*} [Fintype I] [Group L] [Group G]

structure FactorFamily (I L G : Type*) [Group L] [Group G] where
  place : I → Factor L G
  apart : ∀ i j, i ≠ j → ∀ x, (place i).proj ((place j).incl x) = 1

namespace FactorFamily
variable (D : FactorFamily I L G)

omit [Fintype I] in
theorem list_mul (x y : I → L) (l : List I) (nd : l.Nodup) :
    (l.map (fun i => (D.place i).incl (x i * y i))).prod =
      (l.map (fun i => (D.place i).incl (x i))).prod *
      (l.map (fun i => (D.place i).incl (y i))).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    have cm : Commute ((D.place i).incl (y i))
        (l.map (fun j => (D.place j).incl (x j))).prod := by
      apply Commute.list_prod_right
      intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      exact (D.place i).apart _ _ (D.apart i j (fun e => ni (e ▸ hj)) _)
    simp only [List.map_cons,List.prod_cons,ih nd]
    rw [map_mul,mul_assoc,mul_assoc,← mul_assoc ((D.place i).incl (y i)),cm.eq,mul_assoc]

def product : (I → L) →* G where
  toFun x := (Finset.univ.toList.map (fun i => (D.place i).incl (x i))).prod
  map_one' := by simp
  map_mul' x y := D.list_mul x y _ (Finset.nodup_toList _)

theorem projection (x : I → L) (i : I) : (D.place i).proj (D.product x) = x i := by
  classical
  change (D.place i).proj (Finset.univ.toList.map _).prod = _
  rw [map_list_prod,List.map_map,List.prod_map_eq_pow_single i]
  · have count : Finset.univ.toList.count i = 1 :=
      List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)
    simp [(D.place i).left,count]
  intro j ne _
  exact D.apart i j (Ne.symm ne) _

theorem conjugate (x : I → L) (i : I) (g : L) :
    D.product x * (D.place i).incl g * (D.product x)⁻¹ =
      (D.place i).incl (x i * g * (x i)⁻¹) := by
  have e := (D.place i).conjugates (D.product x) ((D.place i).image g)
  rw [D.projection] at e
  rw [mul_inv_eq_iff_eq_mul,map_mul,map_mul,map_inv]
  exact e

theorem continuous [TopologicalSpace L] [TopologicalSpace G] [ContinuousMul G]
    (ct : ∀ i, Continuous (D.place i).incl) : Continuous D.product :=
  continuous_list_prod (f := fun i (x : I → L) => (D.place i).incl (x i))
    Finset.univ.toList (fun i _ => (ct i).comp (continuous_apply i))

end FactorFamily
end
end ACSP.Detection
