import ACSP.DihedralColumnBasis
import ACSP.DihedralOrderReduction

/-! # An integral chart at any split prime of a rational maximal order -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]

theorem stable_coordinates {S : Type} [Ring S] (b : Basis (Fin 4) ℤ S)
    (f : S →+* Matrix (Fin 2) (Fin 2) ℚ_[p]) :
    ∃ c : Basis (Fin 2) ℚ_[p] (Fin 2 → ℚ_[p]),
      ∀ x, ∃ Y, scalarMatrix p Y = inBasis c (f x) := by
  let L := columnSpan b f
  have : Submodule.IsLattice ℚ_[p] L := column_lattice b f
  have h : finrank ℤ_[p] L = 2 :=
    (Submodule.IsLattice.finrank_of_pi ℚ_[p] L).trans (Fintype.card_fin 2)
  let a := finBasisOfFinrankEq ℤ_[p] L h
  exact ⟨a.extendOfIsLattice ℚ_[p],fun x => integral_in_basis a (f x) (column_stable b f x)⟩

namespace AuxiliaryOrder
variable {r : ℕ} (A : AuxiliaryOrder D r) [Fact A.p.Prime] (B : QuaternionModel ℚ D)
local notation "K" => ℚ_[A.p]

include B in
theorem splitting_in_basis (φ : D →+* Matrix (Fin 2) (Fin 2) K)
    (adj : ∀ x, φ (star x) = (φ x).adjugate) :
    ∃ (c : Basis (Fin 2) K (Fin 2 → K)) (T : IntegralSplit A),
      ∀ x : A.S, scalarMatrix A.p (T.matrix x) = inBasis c (φ x) := by
  obtain ⟨b⟩ := order_basis B A.S.toSubalgebra A.maximal.1
  obtain ⟨c,hc⟩ := stable_coordinates b (φ.comp A.S.toSubalgebra.val.toRingHom)
  exact ⟨c,integral_of_stable A B ((inBasis c).toRingEquiv.toRingHom.comp φ)
    (fun x => by change inBasis c (φ (star x)) = (inBasis c (φ x)).adjugate; rw [adj,inBasis_adj])
    (fun x hx => hc ⟨x,hx⟩)⟩

end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
