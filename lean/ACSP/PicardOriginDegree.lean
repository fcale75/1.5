import ACSP.PicardInvariantDifferences
import ACSP.RestrictTranslations

/-! # The degree of a line bundle on the elliptic curve

Use the class of the origin and the description of its translates to
identify the map into the dual. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A : Type} [Field k] [AddCommGroup G] [AddCommGroup A]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 1800000
attribute [local instance] PicardProducts.c PicardProducts.a
variable (v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (P : PicardSystem E.left A)

structure OriginClass (v : Multiplicative G ≃* (pt ⟶ E)) (P : PicardSystem E.left A) where
  base : A
  separates : Function.Injective fun x : G => P.pullClass P (rightTranslate (v (.ofAdd x))).left base
  generates : ∀ a : A, ∃ (n : ℤ) (x : G),
    a = n • base + (P.pullClass P (rightTranslate (v (.ofAdd x))).left base - base)

variable {v P} (O : OriginClass v P)

def OriginClass.delta (x : G) :=
  P.pullClass P (rightTranslate (v (.ofAdd x))).left O.base - O.base

theorem OriginClass.injective : Function.Injective O.delta :=
  fun _ _ h => O.separates (sub_left_injective h)

theorem OriginClass.dual (f : E ⟶ E) [IsMonHom f]
    (base : P.pullClass P f.left O.base = O.base)
    (x y : G) (act : v (.ofAdd y) ≫ f = v (.ofAdd x)) :
    P.pullClass P f.left (O.delta x) = O.delta y := by
  have e := translate_natural f (v (.ofAdd y))
  rw [act] at e
  rw [delta,delta,map_sub,← P.pull_comp P P,← Over.comp_left,← e,Over.comp_left,
    P.pull_comp P P,base]

variable [CharP k 2] [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (S : PicardProducts E)

include S in
theorem OriginClass.add (x y : G) : O.delta (x+y) = O.delta x + O.delta y :=
  map_add (P.difference S.double S.triple (S.universal.faces P S.double S.triple) v O.base) x y

include S in
theorem OriginClass.degree (a : A) :
    ∃ n : ℤ, ∀ y : G, P.pullClass P (rightTranslate (v (.ofAdd y))).left a - a =
      O.delta (n • y) := by
  obtain ⟨n,x,rfl⟩ := O.generates a
  refine ⟨n,fun y => ?_⟩
  have h : O.delta (n • y) = n • O.delta y :=
    map_zsmul (P.difference S.double S.triple (S.universal.faces P S.double S.triple) v O.base) n y
  rw [h,delta,map_add,map_zsmul,P.difference_fixed S,add_sub_add_right_eq_sub,smul_sub]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
