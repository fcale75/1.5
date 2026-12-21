import ACSP.SingularPullback
import Mathlib.Algebra.BigOperators.Finprod

/-! # Trace in degree one for a finite covering

Restriction to any edge of a triangle is a bijection on lifts.
Indeed, both lifts are determined by their value at a common vertex.
This proves the cocycle identity for the sum without choosing sheets. -/
namespace ACSP.Picard.Singular
noncomputable section
open scoped unitInterval
variable {X Y Z W k : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [Field k] {p : C(X,Y)}

structure FiniteCover (p : C(X,Y)) : Prop where
  cover : IsCoveringMap p
  finite : ∀ y, Finite (p ⁻¹' {y})

namespace FiniteCover
variable (h : FiniteCover p)

abbrev Lifts (p : C(X,Y)) (s : C(Z,Y)) := {u : C(Z,X) // p.comp u = s}

def atVertex (s : C(Z,Y)) (z : Z) (u : Lifts p s) : ↥(p ⁻¹' {s z}) :=
  ⟨u.val z,DFunLike.congr_fun u.property z⟩

variable [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]

include h in
theorem vertex_bijective (s : C(Z,Y)) (z : Z) :
    Function.Bijective (atVertex (p := p) s z) := by
  constructor
  · intro u v e
    apply Subtype.ext
    apply DFunLike.coe_injective
    exact h.cover.eq_of_comp_eq u.val.continuous v.val.continuous
      (congrArg DFunLike.coe (u.property.trans v.property.symm)) z (congrArg Subtype.val e)
  rintro ⟨x,hx⟩
  obtain ⟨f,⟨e,hf⟩,_⟩ := h.cover.existsUnique_continuousMap_lifts s z x hx
  exact ⟨⟨f,DFunLike.coe_injective hf⟩,Subtype.ext e⟩

include h in
theorem finite_lifts (s : C(Z,Y)) : Finite (Lifts p s) := by
  let z := Classical.arbitrary Z
  have := h.finite (s z)
  exact Finite.of_injective _ (h.vertex_bijective s z).1

def restrictLift (s : C(Z,Y)) (e : C(W,Z)) (u : Lifts p s) : Lifts p (s.comp e) :=
  ⟨u.val.comp e,congrArg (fun v : C(Z,Y) => v.comp e) u.property⟩

include h in
theorem restrict_bijective [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    (s : C(Z,Y)) (e : C(W,Z)) : Function.Bijective (restrictLift (p := p) s e) := by
  let w := Classical.arbitrary W
  have a := h.vertex_bijective s (e w)
  have b := h.vertex_bijective (s.comp e) w
  refine ⟨fun _ _ eq => a.1 (congrArg (atVertex (s.comp e) w) eq),?_⟩
  intro u
  obtain ⟨v,hv⟩ := a.2 (atVertex _ w u)
  exact ⟨v,b.1 hv⟩

def sumLifts (p : C(X,Y)) (c : C(Z,X) → k) (s : C(Z,Y)) :=
  ∑ᶠ u : Lifts p s, c u.val

include h in
theorem restrict_sum [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    (s : C(Z,Y)) (e : C(W,Z)) (c : C(W,X) → k) :
    sumLifts p c (s.comp e) = sumLifts p (fun u => c (u.comp e)) s := by
  let _ := @Fintype.ofFinite (Lifts p s) (by exact h.finite_lifts s)
  let _ := @Fintype.ofFinite (Lifts p (s.comp e)) (by exact h.finite_lifts _)
  simp only [sumLifts,finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv (Equiv.ofBijective _ (h.restrict_bijective s e)) _ _ (fun _ => rfl)).symm

local instance : ContractibleSpace (↥unitInterval) :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩

local instance : LocallyPathConnectedSpace (↥unitInterval) :=
  Convex.locallyPathConnectedSpace _ (convex_Icc (0:ℝ) 1)


include h in
theorem cocycle (c : cocycles X k) : sumLifts p c.val ∈ cocycles Y k := by
  intro s
  let _ := @Fintype.ofFinite _ (h.finite_lifts s)
  rw [h.restrict_sum s e₀₁,h.restrict_sum s e₁₂,h.restrict_sum s e₀₂]
  simp only [sumLifts,finsum_eq_sum_of_fintype,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => c.property i.val

def cycles (h : FiniteCover p) : cocycles X k →ₗ[k] cocycles Y k where
  toFun c := ⟨sumLifts p c.val,h.cocycle c⟩
  map_add' c d := by
    apply Subtype.ext
    funext s
    let _ := @Fintype.ofFinite _ (h.finite_lifts s)
    change sumLifts p (c.val + d.val) s = sumLifts p c.val s + sumLifts p d.val s
    simp only [sumLifts,finsum_eq_sum_of_fintype,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' r c := by
    apply Subtype.ext
    funext s
    let _ := @Fintype.ofFinite _ (h.finite_lifts s)
    change sumLifts p (r • c.val) s = r • sumLifts p c.val s
    simp only [sumLifts,finsum_eq_sum_of_fintype,Pi.smul_apply,Finset.smul_sum]

def points (p : C(X,Y)) (f : X → k) (y : Y) :=
  sumLifts p (fun s : C(I,X) => f (s 0)) (ContinuousMap.const I y)

theorem cycles_boundary (f : X → k) :
    h.cycles (boundary X k f) = boundary Y k (points p f) := by
  apply Subtype.ext
  funext s
  have eq (i : I) : points p f (s i) =
      sumLifts p (fun u : C(I,X) => f (u i)) s :=
    h.restrict_sum s (ContinuousMap.const I i) (fun u => f (u 0))
  change sumLifts p (boundary X k f).val s = points p f (s 1) - points p f (s 0)
  let _ := @Fintype.ofFinite _ (h.finite_lifts s)
  rw [eq,eq]
  simp only [sumLifts,finsum_eq_sum_of_fintype,← Finset.sum_sub_distrib]
  rfl

def trace (h : FiniteCover p) (k : Type) [Field k] : H1 X k →ₗ[k] H1 Y k :=
  (boundary X k).range.liftQ ((boundary Y k).range.mkQ.comp h.cycles) (by
    rintro _ ⟨f,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨points p f,(h.cycles_boundary f).symm⟩)

end FiniteCover
end
end ACSP.Picard.Singular
