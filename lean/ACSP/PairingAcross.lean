import ACSP.PairingCancellation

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

def Across (T : TensorPairing M N L) (S : TensorPairing A B C)
    (i : (pullback f).obj M ≅ A) (j : (pullback f).obj N ≅ B)
    (k : (pullback f).obj L ≅ C) : Prop :=
  ∀ (U : X.Opens) (x : Γ(M,U)) (y : Γ(N,U)),
    (alongSection k).app U (T.mul U x y) =
      S.mul (f ⁻¹ᵁ U) ((alongSection i).app U x) ((alongSection j).app U y)

theorem along_smul (i : (pullback f).obj M ≅ A) (x : Γ(M,U)) (c : Γ(X,U)) :
    (alongSection i).app U (c • x) =
      f.app U c • (show Γ(A,f ⁻¹ᵁ U) from (alongSection i).app U x) :=
  (alongSection i).app_smul c x

theorem mul_scale (T : TensorPairing M N L) (r s : Γ(X,U)) (x : Γ(M,U)) (y : Γ(N,U)) :
    T.mul U (r • x) (s • y) = r • s • T.mul U x y := by
  rw [_root_.map_smul (T.mul U),LinearMap.smul_apply,_root_.map_smul]

theorem Across.of_cover {ι : Type} {W : ι → X.Opens} (cov : LineAtlas.Covers W)
    (a : LineAtlas M W) (b : LineAtlas N W)
    (step : ∀ (v : ι) (V : X.Opens) (e : V ≤ W v),
      (alongSection k).app V (T.mul V (a.vector e) (b.vector e)) =
      S.mul (f ⁻¹ᵁ V) ((alongSection i).app V (a.vector e)) ((alongSection j).app V (b.vector e))) :
    T.Across S i j k := by
  intro U x y
  apply LineAtlas.ext (M := (pushforward f).obj C) cov
  intro v V l e
  change LocalFrameMap.res C (f.preimage_mono l) _ =
    LocalFrameMap.res C (f.preimage_mono l) _
  erw [alongSection_res k l,← S.natural (f.preimage_mono l),alongSection_res i l,alongSection_res j l,← T.natural l]
  obtain ⟨r,hr⟩ := (a.basis v V e).2 (LocalFrameMap.res M l x)
  obtain ⟨s,hs⟩ := (b.basis v V e).2 (LocalFrameMap.res N l y)
  change r • a.vector e = _ at hr
  change s • b.vector e = _ at hs
  erw [← hr,← hs,T.mul_scale,along_smul k,along_smul k,along_smul i,along_smul j,
    step v V e,S.mul_scale]

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
