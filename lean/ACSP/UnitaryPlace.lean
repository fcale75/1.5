import ACSP.ClosedColumns
import ACSP.FrameBasis

/-!
# A closed copy of SL₃ for every rational orthogonal frame

Keep the original symplectic coordinates for the ambient group,
while using the given frame only to read off the SL₃ matrix.
-/
namespace ACSP.Hermitian.QuaternionModel.Place
open Topology Matrix SplitUnitary Sp
open scoped Matrix
noncomputable section
variable {F D P : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    [NontriviallyNormedField P] [NeZero (2:P)] (v : Place B P) (z : B.PlaneFrame d)

def frameInclusion : SpecialLinearGroup (Fin 3) P →* GroupSp (Fin 3) P :=
  (v.iso d).symm.toMonoidHom.comp
    (ground_coordinates v.δ (B.planeAt d v.σ) (v.frameBasis z)
      (v.local_frame_gram z).choose v.adj (v.local_frame_gram z).choose_spec).inclusion

theorem frame_range : (v.frameInclusion z).range = v.subgroup z := by
  let C := ground_coordinates v.δ (B.planeAt d v.σ) (v.frameBasis z)
    (v.local_frame_gram z).choose v.adj (v.local_frame_gram z).choose_spec
  have eq : (fun i => v.vectorAt (z.vectors i)) = ⇑(v.frameBasis z) :=
    funext fun i => (v.frameBasis_apply z i).symm
  unfold subgroup
  rw [eq,← C.range]
  ext g
  change (∃ X, (v.iso d).symm (C.inclusion X) = g) ↔ ∃ X, C.inclusion X = v.iso d g
  simp only [MulEquiv.symm_apply_eq]

theorem frame_embedding : IsClosedEmbedding (v.frameInclusion z) := by
  let := matrixNorm v.δ
  let action := fun g : GroupSp (Fin 3) P =>
    ((v.iso d g).val : (Fin 3 → B.Local v.σ) → Fin 3 → B.Local v.σ)
  have emb : IsEmbedding action := standard_embedding v.δ v.adj
    (B.localModel v.σ) (localDiagonal d v.σ)
  let C := ground_coordinates v.δ (B.planeAt d v.σ) (v.frameBasis z)
    (v.local_frame_gram z).choose v.adj (v.local_frame_gram z).choose_spec
  apply IsClosedEmbedding.of_comp emb
  have eq : action ∘ v.frameInclusion z =
      fun X => ((C.inclusion X).val : (Fin 3 → B.Local v.σ) → Fin 3 → B.Local v.σ) := by
    funext X
    change (⇑(v.iso d ((v.iso d).symm (C.inclusion X))).val) = _
    rw [MulEquiv.apply_symm_apply]
  rw [eq]
  exact closed_columns v.δ C

def frameEquiv : SpecialLinearGroup (Fin 3) P ≃* v.subgroup z :=
  (MonoidHom.ofInjective (v.frame_embedding z).isEmbedding.injective).trans
    (MulEquiv.subgroupCongr (v.frame_range z))

theorem subgroup_embedding : IsEmbedding (fun g => (v.frameEquiv z g).val) :=
  (v.frame_embedding z).isEmbedding

theorem subgroup_closed : IsClosed (v.subgroup z : Set (GroupSp (Fin 3) P)) := by
  rw [← frame_range]
  exact (v.frame_embedding z).isClosed_range

end
end ACSP.Hermitian.QuaternionModel.Place
