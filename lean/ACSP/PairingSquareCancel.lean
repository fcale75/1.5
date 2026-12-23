import ACSP.PairingFiber

namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {M N L M' N' L' M'' N'' L'' : X.Modules}
  {U V : X.Opens}

variable {F : X.Modules}

/-- Cancelling the vertical factor in a commuting square. -/
theorem Respects.square
    {T : TensorPairing M N L} {R : TensorPairing M N' L'}
    {S : TensorPairing M' N L''} {D : TensorPairing M' N' F}
    {i j : M ≅ M'} {b : N ≅ N'} {p : L ≅ L'} {q : L'' ≅ F}
    {u : L ≅ L''} {v : L' ≅ F}
    (top : T.Respects R (Iso.refl _) b p)
    (bottom : S.Respects D (Iso.refl _) b q)
    (left : T.Respects S i (Iso.refl _) u)
    (right : R.Respects D j (Iso.refl _) v)
    (comm : p ≪≫ v = u ≪≫ q) (line : locallyFreeOne N) : i = j := by
  have a := top.comp right
  have c := left.comp bottom
  rw [Iso.refl_trans,Iso.trans_refl,comm] at a
  rw [Iso.trans_refl,Iso.refl_trans] at c
  exact c.unique a line

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
