import ACSP.DihedralPointComparison

/-! # Restricting the action on the ideal of the point -/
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
namespace PointRestriction
variable (u : x ≫ f = x) (v : y ≫ g = y)
    (e : P.pullClass P f a = a) (t : Q.pullClass Q g b = b)
    (sq : d ≫ f = g ≫ d)

theorem ideal_ratio [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q] :
    ∃ c : k, chain sq (P.idealArrow rx u e) (ideal P Q rx ry h i) =
      chain (rfl : g ≫ d = g ≫ d) (ideal P Q rx ry h i) (Q.idealArrow ry v t) ≫
        (pushforward (g ≫ d)).map (scalarMap q (Q.vanishing ry b) c) := by
  let j := Q.normalIso ry v t
  have co : chain (rfl : g ≫ d = g ≫ d) (alongSection i) (Q.arrow ry v t) =
      alongSection (compositeIso rfl i j) := composite_along rfl i j
  obtain ⟨c,hc⟩ := along_constant ry (Q.line b) (compositeIso rfl i j)
    (chain sq (P.arrow rx u e) (alongSection i))
  rw [← co] at hc
  refine ⟨c,?_⟩
  apply (cancel_mono ((pushforward (g ≫ d)).map (Q.includeVanishing ry b))).mp
  rw [← post_chain,square,← mid_chain,P.ideal_square,pre_chain,hc,
    Category.assoc,← Functor.map_comp,scalar_natural,Functor.map_comp,
    ← Category.assoc (chain _ _ _),← post_chain _ (Q.includeVanishing ry b),Q.ideal_square,← mid_chain,
    square,pre_chain,Category.assoc]

end PointRestriction
end
end ACSP.Inversion.ProjectivePair.Cech
