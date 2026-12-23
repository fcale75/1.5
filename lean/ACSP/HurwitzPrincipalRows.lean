import ACSP.HurwitzPrincipalColumns

/-! # Comparison with the principal condition on quaternionic rows -/
namespace ACSP.Hurwitz.Arithmetic
open Matrix
noncomputable section
open Sp Sp.Parameter.Depth Hermitian Hermitian.QuaternionModel SplitUnitary Module
open ACSP.Arithmetic
open scoped Matrix
variable {I P : Type} [NontriviallyNormedField P] [Fintype I] [DecidableEq I]
    (O : Subring P) (m : ℕ)
local notation "V₀" => Sp.Parameter.lattice (I := I) O
variable {D : Type} [Ring D] [StarRing D] [Algebra P D]
    (B : QuaternionModel P D) (d : I → Pˣ) (δ : D ≃ₐ[P] Two P)
    (adj : ∀ x, δ (star x) = adjugate (δ x))
    (U : Set D) (units : ∀ i, (d i).val ∈ O ∧ (d i).inv ∈ O)
    (order : ∀ a, a ∈ U ↔ ∀ i j, δ a i j ∈ O)
local notation "R₀" => B.standardRows d δ adj
local notation "e₀" => Pi.basisFun D I
local notation "W₀" => LocalIsometry.vectors I U

include units order in
theorem multiple_rows (x : I → D) : Multiple (W₀) m x ↔
    ∀ r, Multiple (V₀) m ((R₀).rows x r) := by
  have h := LocalIsometry.integral_rows B d δ adj O U units order
  exact (multiple_equiv (S := W₀) (T := {y : Fin 2 → Vec I P | ∀ r, y r ∈ (V₀)}) (R₀).rows h m x).trans
    (multiple_pi (fun _ => (V₀)) m _)

include units order in
theorem principal_rows (g : GroupSp I P) :
    Principal O (m:P) g ↔ ∀ i, Multiple (W₀) m
      (LocalIsometry.rows (LocalIsometry.splitEquiv B d δ adj g) i - (e₀) i) := by
  let T (x : Vec I P) := Multiple (V₀) m (act g x - x)
  have test (i : I) : Multiple (W₀) m
      (LocalIsometry.rows (LocalIsometry.splitEquiv B d δ adj g) i - (e₀) i) ↔
      ∀ r, T ((R₀).rows ((e₀) i) r) := by
    rw [multiple_rows O m B d δ adj U units order,LocalIsometry.rows,map_sub]
    exact forall_congr' fun r => by rw [Pi.sub_apply,LocalIsometry.split_rows]
  have right (i : I) : T ((R₀).rows ((e₀) i) 1) ↔ T (Pi.single (.inr i) 1) := by
    rw [B.split_basis_right]
    unfold T act
    rw [mulVec_smul,← smul_sub]
    exact multiple_unit O m (d i) (units i).1 (units i).2 _
  simp only [test,principal_columns]
  constructor
  · intro h i r
    fin_cases r
    · change T ((R₀).rows ((e₀) i) 0)
      rw [B.split_basis_left]
      exact h _
    exact (right i).mpr (h _)
  intro h j
  rcases j with i|i
  · have a := h i 0
    rw [B.split_basis_left] at a
    exact a
  exact (right i).mp (h i 1)

end
end ACSP.Hurwitz.Arithmetic
