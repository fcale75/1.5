import ACSP.PairTopology
import ACSP.RationalAxis
import ACSP.FrameSubgroup

/-!
# The coordinate stabilizer at a split place

Fixing the last quaternionic vector fixes its coordinate functional
by the hermitian pairing. On either matrix row that functional
determines the last symplectic pair.
-/
namespace ACSP.Hermitian.QuaternionModel.Place
open Sp Matrix Module SplitUnitary Topology
open scoped Matrix
noncomputable section
variable {F D P : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Field P] [NeZero (2:P)] (v : Place B P) (d : Fin 3 → Fˣ)

theorem rational_coordinate {g : (B.hermitian d).group} (h : g ∈ B.stabilizer d) :
    v.rational d g ∈ v.coordinate d := by
  change (v.iso d ((v.iso d).symm (B.localGroup d v.σ g))).val (v.localBasis 2) =
    v.localBasis 2
  rw [MulEquiv.apply_symm_apply,← vectorAt_basis,vectorAt,localGroup,extendGroup_point,
    (B.stabilizer_iff d g).mp h]

abbrev model := (B.localModel v.σ).standardRows (localDiagonal d v.σ) v.δ v.adj

theorem prefix_axis (r : Fin 2) :
    prefixVec (n := 2) ((v.model d).rows (v.localBasis 2) r) = 0 := by
  change prefixVec (n := 2) (row v.δ.toRingEquiv v.localBasis
    (gramMatrix (localDiagonal d v.σ)) (v.localBasis 2) r) = 0
  funext i
  rcases i with i|i <;> fin_cases i <;>
    simp [prefixVec,localBasis,row_left,row_right,Pi.basisFun_apply]

theorem coordinate_range : (extendPair 2 P).range = v.coordinate d := by
  ext g
  change _ ↔ ((v.model d).action g).val (v.localBasis 2) = v.localBasis 2
  constructor
  · rintro ⟨h,rfl⟩
    apply (v.model d).rows.injective
    funext r
    rw [RowModel.action_rows,extendPair_act,prefix_axis,act,mulVec_zero]
    exact (congrArg (fun z => appendPair z (pairAt (Fin.last 2)
      ((v.model d).rows (v.localBasis 2) r))) (v.prefix_axis d r).symm).trans (append_prefix _)
  intro fix
  apply (extendPair_range g).mpr
  intro x
  let R := v.model d
  let a := R.twice x
  have h := (R.action g).property a (v.localBasis 2)
  rw [fix,localBasis,pair_axis,pair_axis] at h
  have eq : (R.action g).val a 2 = a 2 :=
    (((localDiagonal d v.σ) 2).isUnit.map (algebraMap P (B.Local v.σ))).mul_left_inj.mp h
  have q : pairAt 2 (R.rows ((R.action g).val a) 0) = pairAt 2 (R.rows a 0) := by
    unfold R model
    rw [pair_row,pair_row,eq]
  rw [RowModel.action_rows,show R.rows a 0 = x from R.twice_row x 0] at q
  exact q

variable [TopologicalSpace P] [IsTopologicalRing P]
def coordinateEquiv : GroupSp (Fin 2) P ≃* (v.coordinate d) :=
  (MonoidHom.ofInjective (embedding_extendPair (n := 2) (P := P)).injective).trans
    (MulEquiv.subgroupCongr (v.coordinate_range d))

theorem coordinate_embedding :
    IsEmbedding (fun g => (v.coordinateEquiv d g).val) := embedding_extendPair

theorem coordinate_closed [T2Space P] :
    IsClosed (v.coordinate d : Set (GroupSp (Fin 3) P)) := by
  rw [← coordinate_range]
  exact closed_extendPair

end
end ACSP.Hermitian.QuaternionModel.Place
