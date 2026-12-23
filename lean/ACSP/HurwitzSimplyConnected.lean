import ACSP.HurwitzPathTransport
import ACSP.HurwitzPresentationTheorem

/-! # Simple connectivity of the cusp complexes X₄ and X₁ in terms of edge paths

Endpoints are fixed throughout. The only moves are deleting a backtrack,
crossing a filled triangle, and the reverses of those two operations. -/
namespace ACSP.Hurwitz.Arithmetic
open ACSP.Hurwitz.Complex
noncomputable section

def edgeSimplyConnected (R : V → V → Prop) : Prop :=
  ∀ p q : V, Nonempty (EdgePath R p q) ∧ ∀ a b : EdgePath R p q, Deform R a b

theorem four_simply_connected (h : HoroballCover) : edgeSimplyConnected E := by
  intro p q
  exact ⟨path_exists connected_four E_symm _ _,
    contract_paths connected_four E_symm ((four_cover h).some.trivializes _)⟩

theorem unit_simply_connected (h : HoroballCover) : edgeSimplyConnected U := by
  intro p q
  exact ⟨path_exists connected_unit U_symm _ _,
    contract_paths connected_unit U_symm
      (finite_geometry.trivializes E_symm ((four_cover h).some.trivializes _))⟩

end
end ACSP.Hurwitz.Arithmetic
