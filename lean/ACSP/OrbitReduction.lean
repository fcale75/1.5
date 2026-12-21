import ACSP.InertiaOrbit

/-! # Two reductions agreeing on invariants agree up to conjugacy on a single element -/
namespace ACSP.OrbitReduction
open Polynomial Filter Topology
noncomputable section
variable {A L G : Type} [CommRing A] [CommRing L] [IsDomain L] [Group G]
    [TopologicalSpace G] [CompactSpace G]
    (a : G → A →+* A) (one : ∀ x, a 1 x = x) (mul : ∀ g h x, a (g*h) x = a g (a h x))
    (lc : ∀ x, IsLocallyConstant (fun g => a g x))
    (p q : A →+* L) (agree : ∀ x, (∀ g, a g x = x) → p x = q x)


include one mul lc agree in
theorem single (x : A) : ∃ g, p (a g x) = q x := by
  classical
  let S := (lc x).range_finite.toFinset
  have mem (y) : y ∈ S ↔ ∃ g, a g x = y := (lc x).range_finite.mem_toFinset
  let P : A[X] := ∏ y ∈ S, (X - C y)
  have fixed (g : G) : P.map (a g) = P := by
    unfold P
    rw [Polynomial.map_prod]
    have left (y) : a g⁻¹ (a g y) = y := by rw [← mul,inv_mul_cancel,one]
    refine Finset.prod_bij (fun y _ => a g y) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨h,rfl⟩ := (mem y).mp hy
      exact (mem _).mpr ⟨g*h,mul g h x⟩
    · exact fun y _ z _ e => (left y).symm.trans ((congrArg (a g⁻¹) e).trans (left z))
    · intro z hz
      obtain ⟨h,rfl⟩ := (mem z).mp hz
      refine ⟨a (g⁻¹*h) x,(mem _).mpr ⟨_,rfl⟩,?_⟩
      rw [← mul,mul_inv_cancel_left]
    · intro y _
      rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  have eq : P.map p = P.map q := by
    ext i
    rw [coeff_map,coeff_map]
    apply agree
    intro g
    rw [← coeff_map,fixed]
  have root : eval (q x) (P.map p) = 0 := by
    rw [eq]
    unfold P
    rw [Polynomial.map_prod,eval_prod,Finset.prod_eq_zero_iff]
    exact ⟨x,(mem _).mpr ⟨1,one x⟩,by simp⟩
  unfold P at root
  rw [Polynomial.map_prod,eval_prod,Finset.prod_eq_zero_iff] at root
  obtain ⟨y,hy,ey⟩ := root
  obtain ⟨g,rfl⟩ := (mem y).mp hy
  refine ⟨g,Eq.symm (sub_eq_zero.mp ?_)⟩
  simpa using ey

end
end ACSP.OrbitReduction
