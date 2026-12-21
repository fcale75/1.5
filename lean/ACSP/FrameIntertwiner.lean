import ACSP.ReadIntertwiner
import ACSP.UnitaryPlace
import ACSP.SplitFrame

/-!
# The local matrix in the moving frame

The symplectic element identifies the standard Levi with the frame
subgroup. One of the two projections of the split quadratic algebra
intertwines the action in the frame with the standard SL₃ action.
-/
namespace ACSP.Hermitian.QuaternionModel.Place
open Matrix Form Module SplitUnitary Sp
open scoped Matrix
noncomputable section
variable {F D P : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    [NontriviallyNormedField P] [CharZero P] (v : Place B P) (z : B.PlaneFrame d)
local notation "κ" => diagonalEmbedding v.δ
local notation "S" => SpecialLinearGroup (Fin 3) P
local notation "S₂" => SpecialLinearGroup (Fin 3) (P × P)
local notation "G" => gramMatrix (localDiagonal d v.σ)

theorem levi_columns (X : S) :
    (v.iso d (specialLevi (Fin 3) P X)).val =
      columnAction κ v.localBasis (graph G X) := by
  let C := ground_coordinates v.δ (B.planeAt d v.σ) v.localBasis G v.adj
    ((B.localModel v.σ).gram_eq (localDiagonal d v.σ))
  exact congrArg Subtype.val (levi_compatibility v.δ.toRingEquiv v.localBasis G κ
    (diagonalEmbedding_apply v.δ) (B.planeAt d v.σ) C v.adj X)

variable (a : GroupSp (Fin 3) P)

theorem conjugate_columns (X : S) :
    (v.iso d (a * specialLevi (Fin 3) P X * a⁻¹)).val =
      columnAction κ (v.localBasis.map (v.iso d a).val) (graph G X) := by
  rw [column_transport,map_mul,map_mul,map_inv,← levi_columns]
  rfl

theorem frame_columns {g : GroupSp (Fin 3) P} (h : g ∈ v.subgroup z) :
    ∃ Y : S₂, (v.iso d g).val = columnAction κ (v.frameBasis z) Y := by
  have e : (fun i => v.vectorAt (z.vectors i)) = ⇑(v.frameBasis z) :=
    funext fun i => (v.frameBasis_apply z i).symm
  change v.iso d g ∈ (B.planeAt d v.σ).special κ _ at h
  rw [e] at h
  exact (special_iff _ _ _ _).mp h

theorem side_of_conjugation (ha : v.Conjugates z a) :
    ∃ (s : Fin 2) (C : GL (Fin 3) P), ∀ (X : S) (Y : S₂),
      (v.iso d (a * specialLevi (Fin 3) P X * a⁻¹)).val = columnAction κ (v.frameBasis z) Y →
      SpecialLinearGroup.toGL X =
        MulAut.conj C (SpecialLinearGroup.toGL (SpecialLinearGroup.map (side P s) Y)) := by
  simp only [v.conjugate_columns a]
  apply choose_side
  intro X
  rw [← v.conjugate_columns]
  exact v.frame_columns z ((ha _).mpr ⟨X,rfl⟩)

end
end ACSP.Hermitian.QuaternionModel.Place
