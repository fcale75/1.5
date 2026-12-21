import ACSP.HeckeAdjoint
import ACSP.EigenScalarExtension

/-!
# Normal Hecke operators

If the inverse double coset is a central translate, the two sums commute.
This allows arbitrary central character on the space of class functions.
-/
namespace ACSP.ClassSet.HeckePlace
open DoubleCoset Weighted
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {U Γ : Subgroup A} (q : HeckePlace U) {z : A} {R : Type} [CommRing R]

theorem translated (hz : ∀ a, Commute z a)
    (h : z * q.element ∈ doubleCoset q.element⁻¹ U U) (x : A) (f : Classes Γ U → R) :
    hecke R Γ U q.opposite.S f (DoubleCoset.mk Γ U x) =
      ∑ d ∈ q.S, f (DoubleCoset.mk Γ U (x * (z*d))) := by
  let S := q.S.map (Equiv.mulLeft z).toEmbedding
  have inside (d : A) (hd : d ∈ S) : d ∈ doubleCoset (z * q.element) U U := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_doubleCoset.mp (q.inside _ he)
    refine mem_doubleCoset.mpr ⟨u,hu,v,hv,?_⟩
    change z * (u * q.element * v) = _
    rw [← mul_assoc, ← mul_assoc, (hz u).eq, mul_assoc u]
  have unique (y : A) (hy : y ∈ doubleCoset (z * q.element) U U) :
      ∃! d, d ∈ S ∧ d⁻¹*y ∈ U := by
    have hy' : z⁻¹ * y ∈ doubleCoset q.element U U := by
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_doubleCoset.mp hy
      refine mem_doubleCoset.mpr ⟨u,hu,v,hv,?_⟩
      rw [← mul_assoc u, ← (hz u).eq, mul_assoc z, mul_assoc z, inv_mul_cancel_left]
    obtain ⟨d,⟨hd,hdy⟩,un⟩ := q.unique _ hy'
    refine ⟨z*d,⟨Finset.mem_map.mpr ⟨d,hd,rfl⟩,by rwa [mul_inv_rev,mul_assoc]⟩,?_⟩
    rintro a ⟨ha,hay⟩
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp ha
    change (z*e)⁻¹ * y ∈ U at hay
    rw [mul_inv_rev,mul_assoc] at hay
    exact congrArg (z * ·) (un e ⟨he,hay⟩)
  have eq : doubleCoset (z * q.element) U U = doubleCoset q.opposite.element U U := by
    rw [q.opposite_element]
    exact doubleCoset_eq_of_mem h
  have k : hecke R Γ U S = hecke R Γ U q.opposite.S := by
    apply hecke_eq_of_representatives inside unique
    · rw [eq]
      exact q.opposite.inside
    rw [eq]
    exact q.opposite.unique
  rw [← k, hecke_apply (Representatives.of_double_coset _ inside unique), Finset.sum_map]
  rfl

theorem normal (hz : ∀ a, Commute z a) (h : z * q.element ∈ doubleCoset q.element⁻¹ U U) :
    Commute (hecke R Γ U q.S) (hecke R Γ U q.opposite.S) := by
  apply LinearMap.ext
  intro f
  funext c
  change hecke R Γ U q.S (hecke R Γ U q.opposite.S f) c =
    hecke R Γ U q.opposite.S (hecke R Γ U q.S f) c
  rw [← out_eq' c, hecke_apply q.representatives, q.translated hz h]
  apply Finset.sum_congr rfl
  intro d _
  rw [q.translated hz h, hecke_apply q.representatives]
  apply Finset.sum_congr rfl
  intro e _
  rw [mul_assoc, ← mul_assoc d, ← (hz d).eq, mul_assoc c.out]

theorem semisimple {K : Type} [Field K] [CharZero K] [Finite (Classes Γ U)]
    (sq : SquareFactors Γ) (hz : ∀ a, Commute z a)
    (h : z * q.element ∈ doubleCoset q.element⁻¹ U U) :
    Module.End.IsSemisimple (hecke K Γ U q.S) := by
  let _ := Fintype.ofFinite (Classes Γ U)
  apply Weighted.semisimple (q.weight_pos (Γ := Γ)) (q.adjoint sq) (q.normal hz h)
  intro x
  funext i
  change (∑ d ∈ q.S, algebraMap ℚ K (x (DoubleCoset.mk Γ U (i.out*d)))) =
    algebraMap ℚ K (∑ d ∈ q.S, x (DoubleCoset.mk Γ U (i.out*d)))
  rw [map_sum]

end
end ACSP.ClassSet.HeckePlace
