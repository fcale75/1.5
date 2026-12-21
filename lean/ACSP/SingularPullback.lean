import ACSP.ComponentInjection

/-!
# Naturality for maps between two covering spaces

The choices of lifts of points need not agree under the map. Their
difference defines a function on the base whose coboundary is the
difference of the two representatives.
-/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section

variable {Γ E Y X k : Type} [Group Γ] [TopologicalSpace E] [TopologicalSpace Y]
    [MulAction Γ E] [Field k]

variable {E' Y' X' : Type} [TopologicalSpace E'] [TopologicalSpace Y']
    [MulAction Γ E'] [MulAction Γ X] [MulAction Γ X']

def pull (f : C(Y',Y)) (k : Type) [Field k] : cocycles Y k →ₗ[k] cocycles Y' k where
  toFun c := ⟨fun p => c.val (f.comp p),fun s => c.property (f.comp s)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullback (f : C(Y',Y)) (k : Type) [Field k] : H1 Y k →ₗ[k] H1 Y' k :=
  (boundary Y k).range.liftQ ((boundary Y' k).range.mkQ.comp (pull f k)) (by
    rintro _ ⟨v,rfl⟩
    change (Submodule.Quotient.mk (p := (boundary Y' k).range) (pull f k (boundary Y k v)) = 0)
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v ∘ f,rfl⟩)

namespace Components
variable (D : Components Γ E Y X) (D' : Components Γ E' Y' X')

theorem natural (f : C(Y',Y)) (g : C(E',E)) (eq : ∀ e, D.p (g e) = f (D'.p e))
    (act : ∀ (γ : Γ) e, g (γ • e) = γ • g e)
    (c : actionCycles Γ X k) (c' : actionCycles Γ X' k)
    (compat : ∀ γ e, c.val γ (D.label (g e)) = c'.val γ (D'.label e)) :
    pullback f k (D.classOf k c) = D'.classOf k c' := by
  let w (e : E') := D.potential k c (g e) - D'.potential k c' e
  let u := w ∘ D'.sectionOf
  have desc (e : E') : u (D'.p e) = w e := by
    obtain ⟨γ,hγ⟩ := D'.translate e
    have h (x : E') : w (γ • x) = w x := by
      unfold w
      rw [act,D.potential_change,D'.potential_change,compat,add_sub_add_left_eq_sub]
    exact (h _).symm.trans (congrArg w hγ)
  change (boundary Y' k).range.mkQ (pull f k (D.descend k c)) =
    (boundary Y' k).range.mkQ (D'.descend k c')
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨u,Subtype.ext ?_⟩
  funext p
  let v := D'.lift p
  have hv (i : I) : D'.p (v i) = p i := congrFun (D'.lift_eq p) i
  have lift : D.p ∘ g.comp v = f.comp p := by
    funext i
    exact (eq _).trans (congrArg f (hv i))
  change u (p 1) - u (p 0) =
    D.value k (D.potential k c) (f.comp p) - D'.value k (D'.potential k c') p
  rw [(D.stable c).compute _ _ lift,(D'.stable c').compute _ v (D'.lift_eq p),
    ← hv 1,← hv 0,desc,desc]
  unfold w
  simp only [ContinuousMap.comp_apply]
  abel

end Components
end
end ACSP.Picard.Singular
