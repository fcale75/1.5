import ACSP.DihedralSurfaceComparison

/-! # Equivariance of restriction followed by division by the section -/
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
variable (sec : functions Y ⟶ Q.vanishing ry b)
    (v : y ≫ g = y) (t : Q.pullClass Q g b = b)
variable (hd : d ≫ p = q) (gen : spans Q ry sec)
    (res : Function.Bijective (induced hd (alongSection i)))
    (mul : Function.Bijective (coefficient q sec))
variable [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q]

include v in
theorem compare_action (u : x ≫ f = x) (e : P.pullClass P f a = a)
    (sq : d ≫ f = g ≫ d) (hf : f ≫ p = p) (hg : g ≫ q = q) :
    ∃ c : k, ∀ w, compareSurface P Q rx ry h i sec hd gen res mul
        (induced hf (P.idealArrow rx u e) w) =
      c • induced hg (functionsMap g) (compareSurface P Q rx ry h i sec hd gen res mul w) := by
  have t' := invariant P Q i e sq
  obtain ⟨c,hc⟩ := equivariant P Q rx ry h i u v e t' sq hf hg hd
  obtain ⟨l,hl⟩ := multiply Q ry sec v t' gen hg
  refine ⟨c*l,fun w => mul.1 ?_⟩
  rw [compare_apply,hc,← compare_apply P Q rx ry h i sec hd gen res mul w,
    hl,_root_.map_smul,mul_smul]

end PointRestriction
end
end ACSP.Inversion.ProjectivePair.Cech
