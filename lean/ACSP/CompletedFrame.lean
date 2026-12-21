import ACSP.CompletedQuadratic
import ACSP.CoordinatePlace

/-!
# The two subgroups over the completion

The change of coefficients from the completion to the chosen copy of ℚₚ
preserves each rational vector and transports the quadratic algebra to
the two diagonal entries. Hence the same determinant-one condition works
for every rational orthogonal frame.
-/
namespace ACSP.Hermitian.QuaternionModel.Place
open NumberField IsDedekindDomain Auxiliary Topology Matrix Module SplitUnitary Sp
open scoped Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {p : ℕ} [Fact p.Prime] (x : Place B ℚ_[p])
local notation "ι" => algebraMap F (x.prime.adicCompletion F)
local notation "C" => B.localModel ι

variable (d : Fin 3 → Fˣ) (g : GroupSp (Fin 3) ℚ_[p])
local notation "b" => Pi.basisFun (B.completed x.prime) (Fin 3)
local notation "G" => gramMatrix (localDiagonal d x.σ)

theorem rows_change (z : Fin 3 → B.completed x.prime) :
    (x.completedRows d).rows z = (x.rowsAt d).rows (x.changeField ∘ z) := by
  funext r l
  change row x.completedSplit b G _ r l =
    row x.δ.toRingEquiv x.localBasis G (x.changeField ∘ z) r l
  rcases l with i | i
  · rw [row_left,row_left]
    rfl
  rw [row_right,row_right]
  rfl

theorem completed_action (z : Fin 3 → D) :
    ((x.completedRows d).equiv g).val (B.toLocal ι ∘ z) =
      x.changeField.symm.toRingHom ∘ (x.iso d g).val (x.vectorAt z) := by
  apply (x.completedRows d).rows.injective
  funext r
  change (x.completedRows d).rows (((x.completedRows d).action g).val _) r = _
  rw [RowModel.action_rows,x.rows_rational,x.rows_change]
  have cancel (u : Fin 3 → B.Local x.σ) :
      x.changeField ∘ (x.changeField.symm.toRingHom ∘ u) = u :=
    funext fun i => x.changeField.apply_symm_apply (u i)
  rw [cancel]
  exact (RowModel.action_rows (x.rowsAt d) g (x.vectorAt z) r).symm

theorem completed_coordinate (hg : g ∈ x.coordinate d) :
    ((x.completedRows d).equiv g).val (b 2) = b 2 := by
  change (x.iso d g).val (x.localBasis 2) = x.localBasis 2 at hg
  rw [← basis_map (B.toLocal ι) 2,x.completed_action,x.vectorAt_basis,hg,basis_map,basis_map]

theorem completed_special {d : Fin 3 → Fˣ} (z : B.PlaneFrame d) (hg : g ∈ x.subgroup z) :
    (x.completedRows d).equiv g ∈ (B.planeAt d ι).special (C).quad.toRingHom
      (fun i => B.toLocal ι ∘ z.vectors i) := by
  have square (a : ℚ_[p] × ℚ_[p]) : x.changeField.symm.toRingHom (diagonalEmbedding x.δ a) =
      (C).quad.toRingHom (x.quadraticPair.symm.toRingHom a) := by
    apply x.changeField.injective
    change x.changeField (x.changeField.symm _) =
      x.changeField ((C).quad (x.quadraticPair.symm a))
    rw [RingEquiv.apply_symm_apply,x.quadratic_diagonal,RingEquiv.apply_symm_apply]
  have vec (y : Fin 3 → D) :
      x.changeField.symm.toRingHom ∘ x.vectorAt y = B.toLocal ι ∘ y := by
    funext i
    apply x.changeField.injective
    apply x.δ.injective
    change x.δ (x.changeField (x.changeField.symm _)) = _
    rw [RingEquiv.apply_symm_apply]
    exact (x.completedSplit_rat (y i)).symm
  change x.iso d g ∈ (B.planeAt d x.σ).special (diagonalEmbedding x.δ)
    (fun i => x.vectorAt (z.vectors i)) at hg
  obtain ⟨A,h⟩ := hg
  refine ⟨SpecialLinearGroup.map x.quadraticPair.symm.toRingHom A,fun j => ?_⟩
  rw [x.completed_action,h,combine_local _ _ _ _ square]
  simp only [vec]
  rfl

end
end ACSP.Hermitian.QuaternionModel.Place
