import ACSP.PairingAcross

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

theorem composite_app (i : (pullback f).obj M ≅ A) (a : (pullback g).obj A ≅ P)
    (U : X.Opens) (x : Γ(M,U)) :
    (alongSection (compositeIso (rfl : g ≫ f = g ≫ f) i a)).app U x =
      (alongSection a).app (f ⁻¹ᵁ U) ((alongSection i).app U x) := by
  rw [← composite_along]
  change P.presheaf.map (𝟙 _) _ = _
  rw [P.presheaf.map_id]
  rfl

theorem Across.comp (t : T.Across S i j k)
    {a : (pullback g).obj A ≅ P} {b : (pullback g).obj B ≅ Q} {c : (pullback g).obj C ≅ R}
    (s : S.Across D a b c) (e : g ≫ f = h) :
    T.Across D (compositeIso e i a) (compositeIso e j b) (compositeIso e k c) := by
  subst h
  intro U x y
  refine (composite_app k c U _).trans ?_
  refine (congrArg ((alongSection c).app (f ⁻¹ᵁ U)) (t U x y)).trans ?_
  refine (s (f ⁻¹ᵁ U) _ _).trans ?_
  exact congrArg₂ (fun u v => D.mul (g ⁻¹ᵁ (f ⁻¹ᵁ U)) u v)
    (composite_app i a U x).symm (composite_app j b U y).symm

theorem Across.pre (s : T.Across S i j k)
    {T' : TensorPairing M' N' L'} {a : M' ≅ M} {b : N' ≅ N} {c : L' ≅ L}
    (t : T'.Respects T a b c) :
    T'.Across S ((pullback f).mapIso a ≪≫ i) ((pullback f).mapIso b ≪≫ j)
      ((pullback f).mapIso c ≪≫ k) := by
  intro U x y
  rw [PointImage.along_pre,PointImage.along_pre,PointImage.along_pre]
  change (alongSection k).app U (c.hom.app U (T'.mul U x y)) = _
  rw [t U]
  exact s U _ _

theorem Across.post (s : T.Across S i j k)
    {A' B' C' : Y.Modules} {S' : TensorPairing A' B' C'} {a : A ≅ A'} {b : B ≅ B'} {c : C ≅ C'}
    (t : S.Respects S' a b c) :
    T.Across S' (i ≪≫ a) (j ≪≫ b) (k ≪≫ c) := by
  intro U x y
  rw [PointImage.along_post,PointImage.along_post,PointImage.along_post]
  change c.hom.app (f ⁻¹ᵁ U) ((alongSection k).app U (T.mul U x y)) = _
  erw [s U]
  exact t _ _ _

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
