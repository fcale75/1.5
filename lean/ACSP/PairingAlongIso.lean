import ACSP.PairingInverseImage
import ACSP.PairingAcrossComposition

namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {M N L M' N' L' M'' N'' L'' : X.Modules}
  {U V : X.Opens}
variable {Y Z : Scheme.{0}} {A B C : Y.Modules} {P Q R : Z.Modules}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {T : TensorPairing M N L} {S : TensorPairing A B C} {D : TensorPairing P Q R}
    {i : (pullback f).obj M ≅ A} {j : (pullback f).obj N ≅ B}
    {k : (pullback f).obj L ≅ C}

theorem transport_respects (T : TensorPairing M N L) (a : M ≅ M') (b : N ≅ N') (c : L ≅ L') :
    T.Respects (T.transport a.symm b.symm c) a b c := by
  intro U x y
  change _ = c.hom.app U (T.mul U (a.inv.app U (a.hom.app U x)) (b.inv.app U (b.hom.app U y)))
  have s : a.inv.app U (a.hom.app U x) = x :=
    congrArg (fun r : M ⟶ M => r.app U x) a.hom_inv_id
  have t : b.inv.app U (b.hom.app U y) = y :=
    congrArg (fun r : N ⟶ N => r.app U y) b.hom_inv_id
  rw [s,t]

def alongIso (T : TensorPairing M N L) (l : locallyFreeOne M) (m : locallyFreeOne N)
    (i : (pullback f).obj M ≅ A) (j : (pullback f).obj N ≅ B) (k : (pullback f).obj L ≅ C) :
    TensorPairing A B C :=
  (T.inverseImage l m f).transport i.symm j.symm k

theorem alongIso_across (T : TensorPairing M N L) (l : locallyFreeOne M) (m : locallyFreeOne N)
    (i : (pullback f).obj M ≅ A) (j : (pullback f).obj N ≅ B) (k : (pullback f).obj L ≅ C) :
    T.Across (T.alongIso l m i j k) i j k := by
  simpa only [Iso.refl_trans,alongIso] using
    (T.inverse_across l m f).post ((T.inverseImage l m f).transport_respects i j k)

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
