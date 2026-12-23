import ACSP.DihedralMatrixGeometry

/-! # Normalizing the scalar in a translation square -/
namespace ACSP.Hermitian.Orders.AuxiliaryOrder
open Matrix Inversion Arithmetic.Dihedral Form.UnitPair.Frame Module
noncomputable section
variable {D V C k : Type} [DivisionRing D] [StarRing D]
    [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ}
    {r : ℕ} (A : AuxiliaryOrder D r) (F : P.Frame m)
    [Field k] [AddCommGroup C]
    {B : PicardAction (inclusion A.S) (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U W : PullbackSpaces B k)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S
local notation "Δ" => F.levelTwo (ι)
local notation "mat" => F.integralRep (ι)
local notation "β" => Matrix.scalar (Fin 3 ⊕ Fin m) A.b
local notation "L" => R.bundle
local notation "Lₚ" => A.p • R.bundle

open Inversion.ProjectivePair.Cech
open scoped Matrix.Module
variable [IsAlgClosed k] {d : AbelianInvariants k} (law : AbelianLaws d)
    {G : ProductModel R U d} {Y T : Type} [AddCommGroup Y] [Module A.S Y] [Group T]
    (e : G.Torsion A.p Y) (H₁ : G.Translations (A.p • R.bundle) T)
    (M : G.MatrixGeometry e H₁)

include M in
theorem geometric_squares : A.translationSquares R U (e.operators H₁ law) := by
  intro a f hf x t h
  have ht := M.over_translation f x t (by
    rcases h with left | ⟨eq,b,hb,et⟩
    · exact .inl left
    exact .inr ⟨eq,b,by rw [← e.operator_at law H₁ b,hb],et⟩)
  obtain ⟨b,hb,act⟩ := M.square law f hf x t ht
  exact ⟨b,e.inj ((e.operator_at law H₁ b).trans hb),act⟩


end
end ACSP.Hermitian.Orders.AuxiliaryOrder
