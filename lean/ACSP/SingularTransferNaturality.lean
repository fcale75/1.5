import ACSP.SingularFiniteTransfer

/-! # Transport of transfer through a commutative square of homeomorphisms -/
namespace ACSP.Picard.Singular
noncomputable section
open scoped unitInterval
variable {X Y Z W k : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [Field k] {p : C(X,Y)}

def continuousOf (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

def pullEquiv (e : X ≃ₜ Y) (k : Type) [Field k] : H1 Y k ≃ₗ[k] H1 X k where
  toLinearMap := pullback (continuousOf e) k
  invFun := pullback (continuousOf e.symm) k
  left_inv x := by
    obtain ⟨c,rfl⟩ := (boundary Y k).range.mkQ_surjective x
    apply congrArg (boundary Y k).range.mkQ
    apply Subtype.ext
    funext s
    exact congrArg c.val (ContinuousMap.ext fun z => e.apply_symm_apply (s z))
  right_inv x := by
    obtain ⟨c,rfl⟩ := (boundary X k).range.mkQ_surjective x
    apply congrArg (boundary X k).range.mkQ
    apply Subtype.ext
    funext s
    exact congrArg c.val (ContinuousMap.ext fun z => e.symm_apply_apply (s z))

namespace FiniteCover
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
  {p' : C(X',Y')} (e : X ≃ₜ X') (f : Y ≃ₜ Y') (comm : ∀ x, p' (e x) = f (p x))

include comm in
theorem transport (h : FiniteCover p) : FiniteCover p' := by
  have eq : ⇑p' = f ∘ ⇑p ∘ e.symm := by
    funext x
    change p' x = f (p (e.symm x))
    rw [← comm,e.apply_symm_apply]
  refine ⟨by rw [eq]; exact (h.cover.comp_homeomorph e.symm).homeomorph_comp f,?_⟩
  intro y
  have := h.finite (f.symm y)
  let g : ↥(p' ⁻¹' {y}) → ↥(p ⁻¹' {f.symm y}) := fun x => ⟨e.symm x.val,by
    change p (e.symm x.val) = f.symm y
    apply f.injective
    rw [← comm,e.apply_symm_apply,f.apply_symm_apply]
    exact x.property⟩
  exact Finite.of_injective g fun _ _ a => Subtype.ext (e.symm.injective (congrArg Subtype.val a))

def liftsEquiv (comm : ∀ x, p' (e x) = f (p x)) (s : C(Z,Y)) :
    Lifts p s ≃ Lifts p' ((continuousOf f).comp s) where
  toFun u := ⟨(continuousOf e).comp u.val,ContinuousMap.ext fun z =>
    (comm _).trans (congrArg f (DFunLike.congr_fun u.property z))⟩
  invFun v := ⟨(continuousOf e.symm).comp v.val,ContinuousMap.ext fun z => by
    apply f.injective
    change f (p (e.symm (v.val z))) = f (s z)
    rw [← comm,e.apply_symm_apply]
    exact DFunLike.congr_fun v.property z⟩
  left_inv u := Subtype.ext (ContinuousMap.ext fun z => e.symm_apply_apply (u.val z))
  right_inv v := Subtype.ext (ContinuousMap.ext fun z => e.apply_symm_apply (v.val z))

local instance : ContractibleSpace (↥unitInterval) :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩

local instance : LocallyPathConnectedSpace (↥unitInterval) :=
  Convex.locallyPathConnectedSpace _ (convex_Icc (0:ℝ) 1)


include comm in
theorem trace_natural (h : FiniteCover p) (h' : FiniteCover p') (x : H1 X' k) :
    h.trace k (pullEquiv e k x) = pullEquiv f k (h'.trace k x) := by
  obtain ⟨c,rfl⟩ := (boundary X' k).range.mkQ_surjective x
  change (boundary Y k).range.mkQ (h.cycles (pull (continuousOf e) k c)) =
    (boundary Y k).range.mkQ (pull (continuousOf f) k (h'.cycles c))
  apply congrArg (boundary Y k).range.mkQ
  apply Subtype.ext
  funext s
  change sumLifts p _ s = sumLifts p' c.val ((continuousOf f).comp s)
  let _ := @Fintype.ofFinite _ (h.finite_lifts s)
  let _ := @Fintype.ofFinite _ (h'.finite_lifts ((continuousOf f).comp s))
  simp only [sumLifts,finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (liftsEquiv e f comm s) _ _ (fun _ => rfl)

include comm in
theorem correspondence_natural (h : FiniteCover p) (h' : FiniteCover p')
    {r : C(X,Y)} {r' : C(X',Y')} (leg : ∀ x, r' (e x) = f (r x)) (x : H1 Y' k) :
    h.trace k (pullback r k (pullEquiv f k x)) =
      pullEquiv f k (h'.trace k (pullback r' k x)) := by
  rw [← trace_natural e f comm h h']
  apply congrArg (h.trace k)
  obtain ⟨c,rfl⟩ := (boundary Y' k).range.mkQ_surjective x
  change (boundary X k).range.mkQ (pull r k (pull (continuousOf f) k c)) =
    (boundary X k).range.mkQ (pull (continuousOf e) k (pull r' k c))
  apply congrArg (boundary X k).range.mkQ
  apply Subtype.ext
  funext s
  exact congrArg c.val (ContinuousMap.ext fun z => (leg (s z)).symm)

end FiniteCover
end
end ACSP.Picard.Singular
