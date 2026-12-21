import ACSP.InversionIntersections
import ACSP.InversionCochains

/-!
# Trace on the disjoint union of all intersections in one degree

The difference of the trace-one function and its image is one in
characteristic two. This gives a single witness for all maximal ideals
of the product ring, including when the degree is above the cover size.
-/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (D : Atlas X s o) (inv : s ≫ s = 𝟙 X) {n : ℕ}

abbrev Atlas.functions (D : Atlas X s o) (n : ℕ) :=
  ∀ J : D.faces n, Γ(X,D.intersection J)

def onFace (J : D.faces n) : Γ(X,D.intersection J) ⟶ Γ(X,D.intersection J) :=
  (affine_action inv (affine_intersection D J) (intersection_stable D J)).choose

theorem onFace_spec (J : D.faces n) :
    Spec.map (onFace D inv J) ≫ (affine_intersection D J).fromSpec =
      (affine_intersection D J).fromSpec ≫ s ∧ Function.Involutive (onFace D inv J).hom :=
  (affine_action inv (affine_intersection D J) (intersection_stable D J)).choose_spec

def onFunctions (n : ℕ) : D.functions n →+* D.functions n where
  toFun f J := (onFace D inv J).hom (f J)
  map_one' := funext fun _ => map_one _
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem onFunctions_inv (n : ℕ) : Function.Involutive (onFunctions D inv n) :=
  fun f => funext fun J => (onFace_spec D inv J).2 (f J)

theorem difference_one (only : OnlyOrigin p s o) (n : ℕ) :
    ∃ t, onFunctions D inv n t - t = 1 := by
  have each (J : D.faces n) : ∃ t, (onFace D inv J).hom t - t = 1 := by
    let i := (affine_intersection D J).fromSpec
    have free := free_on_affine only i (by
      rw [show Set.range i = _ from (affine_intersection D J).range_fromSpec]
      exact away D J) _ (onFace_spec D inv J).1
    obtain ⟨t,ht⟩ := trace_one (onFace_spec D inv J).2 free
    let a := (Spec.preimage (i ≫ p)).hom
    have two : (2 : Γ(X,D.intersection J)) = 0 := by
      have h := congrArg a (show (2 : k) = 0 from CharTwo.two_eq_zero)
      exact (map_ofNat a 2).symm.trans (h.trans (map_zero a))
    have neg : -t = t := neg_eq_of_add_eq_zero_left (by rw [← two_mul,two,zero_mul])
    exact ⟨t,by rw [sub_eq_add_neg,neg,add_comm,ht]⟩
  choose t ht using each
  exact ⟨t,funext ht⟩

theorem free_degree (only : OnlyOrigin p s o) (n : ℕ) :
    Free (onFunctions D inv n) := by
  obtain ⟨t,h⟩ := difference_one D inv only n
  exact fun m hm => ⟨t,fun bad => hm.ne_top (m.eq_top_iff_one.mpr (h ▸ bad))⟩

theorem affine_degree (only : OnlyOrigin p s o) (n : ℕ)
    {M : Type} [AddCommGroup M] [Module (D.functions n) M] (r : M → M)
    (semi : ∀ a x, r (a • x) = onFunctions D inv n a • r x) :
    Nonempty (Affine r) :=
  ⟨{ R := D.functions n
     σ := onFunctions D inv n
     inv := onFunctions_inv D inv n
     free := free_degree D inv only n
     semi := semi }⟩

end
end ACSP.Inversion.ProjectivePair
