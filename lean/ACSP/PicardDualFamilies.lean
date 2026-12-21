import ACSP.PicardTranspose

/-! # Two restrictions of the Poincaré family

The input specifies the classes of the restrictions in both directions.
The pullback by an endomorphism on points of the dual is a consequence. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
open PicardSystem
noncomputable section
variable {k A G Y H : Type} [Field k] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup Y] [AddCommGroup H]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 1500000
attribute [local instance] PicardProducts.c PicardProducts.a
variable {v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)} {ev : H →+ (G →+ Y)}
    {t : H →+ H} {embed : Y →+ A} {P : PicardSystem X.left A} {S : PicardProducts X}

structure DualFamilies (v : Multiplicative G ≃* (pt ⟶ X)) (ev : H →+ (G →+ Y))
    (t : H →+ H) (embed : Y →+ A) (P : PicardSystem X.left A) (S : PicardProducts X) where
  inj : Function.Injective embed
  polar : ∀ a : A, ∃ f : H, ∀ x : G,
    P.pullClass P (rightTranslate (v (.ofAdd x))).left a - a = embed (ev f x)
  family : H → S.C
  first : ∀ (f : H) (x : G),
    S.double.pairValue P (family f) (𝟙 X) (toBase X ≫ v (.ofAdd x)) = embed (ev f x)
  second : ∀ (f : H) (x : G),
    S.double.pairValue P (family f) (toBase X ≫ v (.ofAdd x)) (𝟙 X) = embed (ev (t f) x)

namespace DualFamilies
variable (D : DualFamilies v ev t embed P S)

theorem axes (f : H) : P.normalized S.double (D.family f) := by
  constructor
  · simpa only [ofAdd_zero,map_one,comp_one,map_zero] using D.first f 0
  simpa only [ofAdd_zero,map_one,comp_one,map_zero] using D.second f 0

variable [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]

include D in
theorem transpose (g : X ⟶ X) (u : G →+ G)
    (act : ∀ x, v (.ofAdd x) ≫ g = v (.ofAdd (u x)))
    (f h : H) (pre : ∀ x, ev h x = ev f (u x)) (x : G) :
    P.pullClass P g.left (embed (ev (t f) x)) = embed (ev (t h) x) := by
  rw [← D.second,← D.second h]
  apply S.universal.transpose P S.double (D.axes f) (D.axes h) g
  intro y
  obtain ⟨z,rfl⟩ := v.surjective y
  change S.double.pairValue P (D.family f) (𝟙 X) (toBase X ≫ v (.ofAdd z.toAdd) ≫ g) =
    S.double.pairValue P (D.family h) (𝟙 X) (toBase X ≫ v (.ofAdd z.toAdd))
  rw [act,D.first,D.first,pre]

include D in
theorem action (g : X ⟶ X) (u : G →+ G)
    (act : ∀ x, v (.ofAdd x) ≫ g = v (.ofAdd (u x)))
    (f h : H) (pre : ∀ x, ev h x = ev f (u x))
    (onto : Function.Surjective (ev (t f))) (dual : Y →+ Y)
    (formula : ∀ x, dual (ev (t f) x) = ev (t h) x) (y : Y) :
    P.pullClass P g.left (embed y) = embed (dual y) := by
  obtain ⟨x,rfl⟩ := onto y
  rw [formula]
  exact D.transpose g u act f h pre x

end DualFamilies
end
end ACSP.Inversion.ProjectivePair.Cech
