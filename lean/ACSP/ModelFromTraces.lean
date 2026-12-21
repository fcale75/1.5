import ACSP.OneSimpleTrace
import ACSP.AxisIrreducible
import ACSP.SplitObstruction

/-!
# Transport of integral points using global traces

The additive subgroup of points is pulled back by a global intertwiner.
The local action can be reducible, including a nonsplit extension.
-/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
variable {G W k R Ω A : Type} [Group G] [Group W] [Field k] [CommRing R]
    [Field Ω] [Algebra R Ω] [CommRing A] [Algebra R A]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {j : W →* G} {ρ σ : G →* GL (Fin 2) k}

def Coordinates.pull (C : Coordinates A τ σ j)
    (e : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k))
    (comm : ∀ g x, e (linear ρ g x) = linear σ g (e x)) : Coordinates A τ ρ j := by
  let H := C.H.comap e.toAddMonoidHom
  let l : H →+ C.H := {
    toFun x := ⟨e x.val,x.property⟩
    map_zero' := Subtype.ext (map_zero e)
    map_add' x y := Subtype.ext (map_add e x.val y.val) }
  refine { H := H, span := ?_, stable := ?_, Δ := C.Δ, P := C.P ∘ l,
           sep := C.sep.comp ?_, law := ?_, equiv := ?_ }
  · apply Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
    rw [Submodule.map_span,Submodule.map_top,LinearEquiv.range]
    change Submodule.span k (e '' (e ⁻¹' (C.H : Set (Fin 2 → k)))) = ⊤
    rw [Set.image_preimage_eq _ e.surjective,C.span]
  · intro g x hx
    change e (linear ρ (j g) x) ∈ C.H
    rw [comm]
    exact C.stable g (e x) hx
  · intro x y eq
    exact Subtype.ext (e.injective (congrArg Subtype.val eq))
  · intro x y a
    simp only [Function.comp_apply,map_add,C.law]
  · intro g x y eq
    apply C.equiv g (l x) (l y)
    exact (comm (j g) x.val).symm.trans (congrArg e eq)

theorem HasModel.of_trace [IsAlgClosed k] (model : HasModel τ j σ)
    (irr : Absolute ρ) (tr : ∀ g, (ρ g).val.trace = (σ g).val.trace) :
    HasModel τ j ρ := by
  have : (linear ρ).IsIrreducible := by
    have id : (GeneralLinearGroup.map (RingHom.id k)).comp ρ = ρ := by
      ext g i j
      rfl
    simpa only [id] using irr k (RingHom.id k)
  obtain ⟨e,comm⟩ := SimpleTrace.of_one_simple (linear ρ) (linear σ) (by
    intro g
    simpa only [linear,MonoidHom.coe_mk,OneHom.coe_mk,Matrix.trace_toLin'_eq] using tr g)
  obtain ⟨M⟩ := model
  let := M.ring
  let := M.algebra
  let := M.finite
  exact ⟨{ A := M.A, coordinates := M.coordinates.pull e comm }⟩

end
end ACSP.TwoLines
