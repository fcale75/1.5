import ACSP.OddTowerBlockShear
import ACSP.OddTowerBlockModel

/-! # The chosen diagonal subgroup in the split quaternionic plane -/
namespace ACSP.Hermitian.QuaternionModel
open Sp Sp.PlaneTest Matrix SplitUnitary
open scoped Matrix
noncomputable section

section
variable {I J P D : Type} [Field P] [Ring D] [StarRing D] [Algebra P D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (B : QuaternionModel P D)
    (δ : D ≃ₐ[P] Two P) (adj : ∀ x, δ (star x) = adjugate (δ x))

theorem edit_gram (j : I) (a : Pˣ) :
    edit j a 0 = gramMatrix (fun i => if i = j then a else 1) := by
  apply Units.ext
  rw [scale_matrix]
  change _ = diagonal (fun i => (if i = j then a else 1).val)
  congr 1
  funext i
  split <;> rfl

theorem scale_block (c : I ⊕ J → Pˣ) (j : I) (a : Pˣ) :
    B.block c ((B.standardRows (c ∘ Sum.inl) δ adj).equiv (levi (edit j a 0))) =
      (B.standardRows c δ adj).equiv (levi (edit (.inl j) a 0)) := by
  rw [edit_gram,edit_gram]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext i
  apply δ.injective
  cases i with
  | inl i =>
    change δ (((B.standardRows (c ∘ Sum.inl) δ adj).equiv _).val (x ∘ Sum.inl) i) = _
    erw [torus_apply,torus_apply]
    simp
  | inr i =>
    change δ (x (.inr i)) = _
    erw [torus_apply]
    have one : diagonalPair (1:P) 1 = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> rfl
    simp [one]
end

namespace SplitAtPlace
variable {F D P J : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Fintype J] [DecidableEq J]
    (d : Fin 3 ⊕ J → Fˣ) [Field P] (v : SplitAtPlace B P)

theorem on_scales : OnScales (v.splitBlock d) := by
  intro a
  apply (v.rowsAt d).equiv.injective
  rw [splitBlock_apply]
  exact (B.localModel v.σ).scale_block v.δ v.adj (localDiagonal d v.σ) 1 a

end SplitAtPlace
end
end ACSP.Hermitian.QuaternionModel
