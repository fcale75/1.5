import ACSP.DihedralSectionScalar

/-! # Comparing the pointed cohomology with functions on the surface -/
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
open CategoryTheory.Limits hiding pullback

include gen in
theorem eval_zero (w : Sections q (Q.rep b) ⊤) : Q.evalSections ry b w = 0 := by
  obtain ⟨c,rfl⟩ := gen w
  rw [_root_.map_smul,PicardSystem.evalSections,LinearMap.comp_apply]
  have e : (sec ≫ Q.includeVanishing ry b) ≫ Q.evaluate ry b = 0 := by
    rw [Category.assoc,PicardSystem.includeVanishing,kernel.condition,comp_zero]
  have z : onSections q (Q.evaluate ry b) ⊤
      ((sec ≫ Q.includeVanishing ry b).app ⊤ (constantOne ⊤)) = 0 := by
    change ((sec ≫ Q.includeVanishing ry b) ≫ Q.evaluate ry b).app ⊤ (constantOne ⊤) = 0
    rw [e]
    rfl
  rw [z,map_zero,smul_zero]

include i in
theorem invariant (e : P.pullClass P f a = a) (sq : d ≫ f = g ≫ d) :
    Q.pullClass Q g b = b := by
  have eq := (P.pull_iff Q d a b).mpr ⟨i⟩
  rw [← eq,← P.pull_comp Q Q,← sq,P.pull_comp P Q,e]

def compareSurface :
    space p (P.vanishing rx a) ≃ₗ[k] space q (functions Y) :=
  (LinearEquiv.ofBijective _ (bijective P Q rx ry h i hd
    (eval_zero Q ry sec gen) res)).trans (LinearEquiv.ofBijective _ mul).symm

theorem compare_apply (w : space p (P.vanishing rx a)) :
    coefficient q sec (compareSurface P Q rx ry h i sec hd gen res mul w) =
      pointed P Q rx ry h i hd w :=
  (LinearEquiv.ofBijective _ mul).apply_symm_apply _

end PointRestriction
end
end ACSP.Inversion.ProjectivePair.Cech
