import ACSP.PairingAlongIso
import ACSP.PairingFrameTest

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

theorem Across.of_comp (s : T.Across S i j k)
    (l : locallyFreeOne M) (m : locallyFreeOne N)
    (a : (pullback g).obj A ≅ P) (b : (pullback g).obj B ≅ Q)
    (c : (pullback g).obj C ≅ R) (e : g ≫ f = h)
    (t : T.Across D (compositeIso e i a) (compositeIso e j b) (compositeIso e k c)) :
    S.Across D a b c := by
  have la : locallyFreeOne A := by
    intro y
    obtain ⟨U,u,x,hx⟩ := l (f y)
    exact ⟨f ⁻¹ᵁ U,u,_,alongSection_frame i hx⟩
  have lb : locallyFreeOne B := by
    intro y
    obtain ⟨U,u,x,hx⟩ := m (f y)
    exact ⟨f ⁻¹ᵁ U,u,_,alongSection_frame j hx⟩
  have r := S.alongIso_across la lb a b c
  have w : (S.alongIso la lb a b c).Respects D (Iso.refl _) (Iso.refl _) (Iso.refl _) := by
    apply (s.comp r e).cancel _ l m
    simpa only [Iso.trans_refl] using t
  simpa only [Iso.trans_refl] using r.post w

theorem Across.respects_after (s : T.Across S i j k)
    (l : locallyFreeOne M) (m : locallyFreeOne N)
    {A' B' C' : Y.Modules} {a : (pullback f).obj M' ≅ A'}
    {b : (pullback f).obj N' ≅ B'} {c : (pullback f).obj L' ≅ C'}
    {T' : TensorPairing M' N' L'} {S' : TensorPairing A' B' C'}
    (t : T'.Across S' a b c) {u : M ≅ M'} {v : N ≅ N'} {w : L ≅ L'}
    (e : T.Respects T' u v w) :
    S.Respects S' (i.symm ≪≫ (pullback f).mapIso u ≪≫ a)
      (j.symm ≪≫ (pullback f).mapIso v ≪≫ b) (k.symm ≪≫ (pullback f).mapIso w ≪≫ c) := by
  apply s.cancel _ l m
  simpa only [← Iso.trans_assoc,Iso.self_symm_id,Iso.refl_trans] using t.pre e

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
