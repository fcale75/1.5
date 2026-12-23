import ACSP.DihedralRestrictSquare

/-! # Projective equivariance on first cohomology with the ideal of the point -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain FirstPull
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {x : Spec (CommRingCat.of k) ⟶ X} {y : Spec (CommRingCat.of k) ⟶ Y}
    {d : Y ⟶ X} {f : X ⟶ X} {g : Y ⟶ Y}
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X A) (Q : PicardSystem Y B)
    (rx : x ≫ p = 𝟙 _) (ry : y ≫ q = 𝟙 _)
    {a : A} {b : B} (h : y ≫ d = x)
    (i : (pullback d).obj (P.rep a) ≅ Q.rep b)

theorem FirstPull.induced_scalar (hd : d ≫ p = q) {L : X.Modules} {M : Y.Modules}
    (l : L ⟶ (pushforward d).obj M) (s : k) (w : space p L) :
    induced hd (l ≫ (pushforward d).map (scalarMap q M s)) w = s • induced hd l w := by
  apply (identify q M).injective
  rw [induced_apply,_root_.map_smul,induced_apply,linear_scalar]


namespace PointRestriction
variable (u : x ≫ f = x) (v : y ≫ g = y)
    (e : P.pullClass P f a = a) (t : Q.pullClass Q g b = b)
    (sq : d ≫ f = g ≫ d)
include sq in
theorem equivariant [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q]
    (hf : f ≫ p = p) (hg : g ≫ q = q) (hd : d ≫ p = q) :
    ∃ c : k, ∀ w, pointed P Q rx ry h i hd (induced hf (P.idealArrow rx u e) w) =
      c • induced hg (Q.idealArrow ry v t) (pointed P Q rx ry h i hd w) := by
  obtain ⟨c,hc⟩ := ideal_ratio P Q rx ry h i u v e t sq
  have over : (g ≫ d) ≫ p = q := by rw [Category.assoc,hd,hg]
  refine ⟨c,fun w => ?_⟩
  unfold pointed
  rw [← induced_comp hf hd over sq,hc,induced_scalar,induced_comp hd hg]

end PointRestriction
end
end ACSP.Inversion.ProjectivePair.Cech
