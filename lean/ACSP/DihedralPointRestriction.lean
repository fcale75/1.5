import ACSP.DihedralFiberTransport

/-! # Restriction on sections vanishing at the point -/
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

def sequence :
    PointImage.sequence (P.evaluate rx a) ⟶
      (PointImage.sequence (Q.evaluate ry b)).map (pushforward d) := by
  let T := PointImage.sequence (Q.evaluate ry b)
  have : Mono (T.map (pushforward d)).f := (pushforward d).map_mono T.f
  have ex := (PointImage.short (Q.evaluate ry b)).exact.map_of_mono_of_preservesKernel
    (pushforward d) inferInstance inferInstance
  have hz : (P.includeVanishing rx a ≫ alongSection i) ≫
      (pushforward d).map (Q.evaluate ry b) = 0 := by
    rw [Category.assoc,P.fiber_square Q rx ry h i,← Category.assoc,PicardSystem.includeVanishing,
      CategoryTheory.Limits.kernel.condition,CategoryTheory.Limits.zero_comp]
  exact ⟨ex.lift _ hz,alongSection i,(P.fiberMap Q rx ry h i).hom,ex.lift_f _ hz,
    P.fiber_square Q rx ry h i⟩

def ideal : P.vanishing rx a ⟶ (pushforward d).obj (Q.vanishing ry b) :=
  (sequence P Q rx ry h i).τ₁

theorem square : ideal P Q rx ry h i ≫ (pushforward d).map (Q.includeVanishing ry b) =
    P.includeVanishing rx a ≫ alongSection i :=
  (sequence P Q rx ry h i).comm₁₂

variable (hd : d ≫ p = q)

def pointed : space p (P.vanishing rx a) →ₗ[k] space q (Q.vanishing ry b) :=
  induced hd (ideal P Q rx ry h i)

theorem forget (v : space p (P.vanishing rx a)) :
    Q.forgetPoint ry b (pointed P Q rx ry h i hd v) =
      induced hd (alongSection i) (P.forgetPoint rx a v) :=
  coefficient_natural hd _ _ _ _ (square P Q rx ry h i).symm v

theorem connect (v : Sections p ((pushforward x).obj (P.fiberZero x)) ⊤) :
    pointed P Q rx ry h i hd (connecting p (PointImage.short (P.evaluate rx a)) v) =
      connecting q (PointImage.short (Q.evaluate ry b))
        ((P.fiberMap Q rx ry h i).hom.app ⊤ v) :=
  connecting_natural hd (PointImage.short (P.evaluate rx a))
    (PointImage.short (Q.evaluate ry b)) (sequence P Q rx ry h i) v

end PointRestriction
end
end ACSP.Inversion.ProjectivePair.Cech
