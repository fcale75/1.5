import ACSP.LineFrameTensorValue

/-! # The pointwise class of a tensor product is the product of the pointwise classes -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)
variable (A : PointFrames p r M) (D : PointFrames p r N) (T : TensorPairing M N L)

variable [AddCommGroup P] {R : LocalFunctions k P}

include T in
theorem same_tensor (g : Germs r R) :
    R.Same (A.coordinates * D.coordinates) B.coordinates := by
  apply B.same_of_local g _ (B.tensorScalar A D T)
  intro x
  obtain ⟨U,hu,s,_,hs⟩ := A.compatible_coordinates x
  obtain ⟨V,hv,t,_,ht⟩ := D.compatible_coordinates x
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  refine ⟨U ⊓ V,⟨hu,hv⟩,T.mul _ (LocalFrameMap.res M i s) (LocalFrameMap.res N j t),fun y hy => ?_⟩
  rw [B.ev_tensor A D T,A.ev_restrict,D.ev_restrict,Pi.mul_apply,Pi.mul_apply,
    Units.val_mul,← mul_assoc,mul_mul_mul_comm,hs,ht,one_mul,one_mul]

variable (C : PointFrames p r M)

include D in
theorem same_fourth (g : Germs r R) (sq : TensorPairing M M N) (four : TensorPairing N N L) :
    R.Same ((C.coordinates*C.coordinates)*(C.coordinates*C.coordinates)) B.coordinates := by
  have h := D.same_tensor C C sq g
  exact (R.same_mul h h).chain (B.same_tensor D D four g)

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
