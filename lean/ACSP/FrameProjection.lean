import ACSP.UnitaryPlace
import ACSP.LargeReflection

/-!
# Projection of a rational matrix in the frame to the split copy of SL₃

The first projection determines the second since both preserve the form.
-/
namespace ACSP.Hermitian.QuaternionModel.Place
open Matrix Module SplitUnitary Form Sp
open scoped Matrix
noncomputable section

variable {F D P : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    [NontriviallyNormedField P] [NeZero (2:P)] (v : Place B P) (z : B.PlaneFrame d)
local notation "E" => QuadraticAlgebra F B.a 0

def firstEmbedding : E →+* P := (RingHom.fst P P).comp (B.extendQuad v.σ v.root)

set_option maxHeartbeats 800000 in
theorem frame_projection {g : (B.hermitian d).group} (X : SpecialLinearGroup (Fin 3) E)
    (act : ∀ j, g.val (z.vectors j) = combine B.quad.toRingHom z.vectors X.val j) :
    v.frameInclusion z (SpecialLinearGroup.map v.firstEmbedding X) = v.splitMap d g := by
  let C := ground_coordinates v.δ (B.planeAt d v.σ) (v.frameBasis z)
    (v.local_frame_gram z).choose v.adj (v.local_frame_gram z).choose_spec
  let M := SpecialLinearGroup.map (B.extendQuad v.σ v.root) X
  have col : (B.localGroup d v.σ g).val =
      columnAction (diagonalEmbedding v.δ) (v.frameBasis z) M := by
    apply LinearEquiv.toLinearMap_injective
    apply (v.frameBasis z).ext
    intro l
    rw [LinearEquiv.coe_coe,LinearEquiv.coe_coe,columnAction_apply,v.frameBasis_apply,vectorAt,
      localGroup,extendGroup_point,act]
    rw [combine_local (B.toLocal v.σ) (B.extendQuad v.σ v.root) B.quad.toRingHom _
      (B.local_diagonal v.σ v.root v.nr v.nb)]
    rw [show (fun i => B.toLocal v.σ ∘ z.vectors i) = ⇑(v.frameBasis z) from
      funext fun i => (v.frameBasis_apply z i).symm]
  have eq := (C.test M).mp (col ▸ (B.localGroup d v.σ g).property)
  change (v.iso d).symm (C.inclusion (left M)) = (v.iso d).symm (B.localGroup d v.σ g)
  apply congrArg
  apply Subtype.ext
  rw [col,eq]
  rfl

end
end ACSP.Hermitian.QuaternionModel.Place
