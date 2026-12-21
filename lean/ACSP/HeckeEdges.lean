import ACSP.EdgeWeights
import ACSP.HeckeSum

/-! # Reversing a Hecke edge on the quotient by a compact open subgroup -/
namespace ACSP.ClassSet
open DoubleCoset MulAction
noncomputable section
variable {A : Type} [Group A] {U : Subgroup A} (Γ : Subgroup A)

theorem same_class (x y : A) :
    mk Γ U x = mk Γ U y ↔ (y : A ⧸ U) ∈ orbit Γ (x : A ⧸ U) := by
  rw [DoubleCoset.eq, mem_orbit_iff]
  constructor
  · rintro ⟨g,hg,u,hu,rfl⟩
    exact ⟨⟨g,hg⟩,(QuotientGroup.mk_mul_of_mem _ hu).symm⟩
  rintro ⟨g,hg⟩
  change ((g.val*x : A) : A ⧸ U) = (y : A ⧸ U) at hg
  exact ⟨g,g.property,_,QuotientGroup.eq.mp hg,(mul_inv_cancel_left _ _).symm⟩

variable [TopologicalSpace A] [IsTopologicalGroup A]

theorem finite_suborbits (cp : IsCompact (U : Set A)) (op : IsOpen (U : Set A)) :
    FiniteSuborbits Γ (A ⧸ U) := by
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp cp
  let _ : DiscreteTopology (A ⧸ U) := QuotientGroup.discreteTopology op
  intro x y
  induction x using QuotientGroup.induction_on with | _ x =>
  induction y using QuotientGroup.induction_on with | _ y =>
  let f : U → A ⧸ U := fun u => QuotientGroup.mk (x * u.val * x⁻¹ * y)
  have cf : Continuous f := QuotientGroup.continuous_mk.comp
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul continuous_const)
  apply (isCompact_range cf).finite_of_discrete.subset
  intro z hz
  obtain ⟨g,rfl⟩ := mem_orbit_iff.mp hz
  have h : ((g.val.val * x : A) : A ⧸ U) = (x : A ⧸ U) := g.property
  refine ⟨⟨_,QuotientGroup.eq.mp h.symm⟩,?_⟩
  change ((x * (x⁻¹ * (g.val.val * x)) * x⁻¹ * y : A) : A ⧸ U) = ↑(g.val.val * y)
  rw [mul_inv_cancel_left, mul_inv_cancel_right]

namespace HeckePlace
variable {Γ} (q : HeckePlace U)

def opposite : HeckePlace U := {q with a := q.a⁻¹}

omit [IsTopologicalGroup A] in
theorem opposite_element : q.opposite.element = q.element⁻¹ := map_inv _ _

open scoped Classical in
def neighbors (x : A) : Finset (A ⧸ U) := q.S.image (fun d => QuotientGroup.mk (x*d))

theorem sum_neighbors (x : A) (f : A ⧸ U → ℚ) :
    ∑ z ∈ q.neighbors x, f z = ∑ d ∈ q.S, f (QuotientGroup.mk (x*d)) := by
  classical
  apply Finset.sum_image
  intro d hd e he h
  apply q.representatives.distinct _ hd _ he
  have k : (x*d)⁻¹ * (x*e) ∈ U := QuotientGroup.eq.mp h
  simpa [mul_assoc] using k

theorem neighbor_of_mem (x y : A) (h : x⁻¹ * y ∈ doubleCoset q.element U U) :
    (y : A ⧸ U) ∈ q.neighbors x := by
  classical
  obtain ⟨d,hd,e⟩ := (q.unique _ h).exists
  apply Finset.mem_image.mpr
  exact ⟨d,hd,QuotientGroup.eq.mpr (by rwa [mul_inv_rev, mul_assoc])⟩

theorem reverse (x y : A) (z : A ⧸ U) (hz : z ∈ q.neighbors x) (g : Γ)
    (e : g • z = (y : A ⧸ U)) : g • (x : A ⧸ U) ∈ q.opposite.neighbors y := by
  classical
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
  change ((g.val * (x*d) : A) : A ⧸ U) = (y : A ⧸ U) at e
  have h : y⁻¹ * (g.val * (x*d)) ∈ U := QuotientGroup.eq.mp e.symm
  apply q.opposite.neighbor_of_mem y (g.val*x)
  rw [q.opposite_element]
  obtain ⟨a,ha,b,hb,eq⟩ := mem_doubleCoset.mp (q.inside _ hd)
  refine mem_doubleCoset.mpr ⟨_,U.mul_mem h (U.inv_mem hb),_,U.inv_mem ha,?_⟩
  rw [eq]
  simp [mul_assoc]

end HeckePlace
end
end ACSP.ClassSet
