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

variable {A' B' C' : Y.Modules} {S' : TensorPairing A' B' C'} {a : A ≅ A'} {b : B ≅ B'} {c : C ≅ C'}

theorem Respects.of_frames {ι : Type} {W : ι → Y.Opens} (cov : LineAtlas.Covers W)
    (d : LineAtlas A W) (e : LineAtlas B W)
    (step : ∀ v : ι, c.hom.app (W v) (S.mul _ (d.e v) (e.e v)) =
      S'.mul _ (a.hom.app (W v) (d.e v)) (b.hom.app (W v) (e.e v))) :
    S.Respects S' a b c := by
  intro U x y
  apply LineAtlas.ext cov
  intro v V l m
  rw [← naturality,← S.natural,← S'.natural,← naturality,← naturality]
  obtain ⟨r,hr⟩ := (d.basis v V m).2 (LocalFrameMap.res A l x)
  obtain ⟨s,hs⟩ := (e.basis v V m).2 (LocalFrameMap.res B l y)
  rw [← hr,← hs,S.mul_scale,Hom.app_smul,Hom.app_smul,Hom.app_smul,Hom.app_smul,
    S'.mul_scale,S.natural,naturality,step v,← S'.natural,naturality,naturality]

theorem Across.cancel (s : T.Across S i j k)
    (t : T.Across S' (i ≪≫ a) (j ≪≫ b) (k ≪≫ c)) (left : locallyFreeOne M)
    (right : locallyFreeOne N) : S.Respects S' a b c := by
  obtain ⟨W,cov,⟨d⟩,⟨e⟩⟩ := LineAtlas.common left right
  let W' := fun v => f ⁻¹ᵁ W v
  let d' : LineAtlas A W' := ⟨fun v => (alongSection i).app _ (d.e v),
    fun v => alongSection_frame i (d.basis v)⟩
  let e' : LineAtlas B W' := ⟨fun v => (alongSection j).app _ (e.e v),
    fun v => alongSection_frame j (e.basis v)⟩
  apply Respects.of_frames (show LineAtlas.Covers W' from fun z => cov (f z)) d' e'
  intro v
  have h := t (W v) (d.e v) (e.e v)
  rw [PointImage.along_post,PointImage.along_post,PointImage.along_post] at h
  exact (congrArg (c.hom.app _) (s (W v) (d.e v) (e.e v)).symm).trans h

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
