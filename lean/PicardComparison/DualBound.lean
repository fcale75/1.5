import CharacterBound
import OddComplement

/-! # The kernel of the dual injects into the characters of the kernel

For fg = gf = [n], use the character of a class on Y killed by [n].
If f* kills the class, its character vanishes on ker g by functoriality.
It therefore factors through g(Y[n]), a subgroup of ker f.
-/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index

open Snapper

open Euler

open OddCohomology

theorem dual_le (f : X ⟶ Y) [IsMonHom f] (g : Y ⟶ X) [IsMonHom g] (j : OddIndex)
    (fg : f ≫ g = (𝟙 X)^j.n) (gf : g ≫ f = (𝟙 Y)^j.n) :
    degree (D.dual E f).left ≤ degree f.left := by
  obtain ⟨fin,et,sur⟩ := odd_factor_cover f g j fg gf
  obtain ⟨fin',et',sur'⟩ := odd_factor_cover (D.dual E f) (E.dual D g) j
    (dual_factor E D g f j.n gf) (dual_factor D E f g j.n fg)
  rw [← deck_degree,← deck_degree]
  have := PrimeProduct.commutes X 2
  have := PrimeProduct.commutes Y 2
  have := finiteDeck f
  let u : Multiplicative (Additive (pt ⟶ X)) ≃* (pt ⟶ X) := MulEquiv.refl _
  let v : Multiplicative (Additive (pt ⟶ Y)) ≃* (pt ⟶ Y) := MulEquiv.refl _
  have killed (z : deckSubgroup (D.dual E f)) : Q.pullClass P f.left (E.cl z.val) = 0 := by
    rw [← D.dual_eval,(deck_at_origin _ _).mp z.property,one_comp,D.cl_one]
  let t : deckSubgroup (D.dual E f) → Q.killedClasses j := fun z =>
    ⟨E.cl z.val,by
      change Q.pullClass Q ((𝟙 Y)^j.n).left _ = 0
      rw [← gf,Over.comp_left,Q.pull_comp P Q,killed,map_zero]⟩
  have ti : Function.Injective t := fun a b e => Subtype.ext (E.cl_injective (congrArg Subtype.val e))
  let K := killedBy (Additive (pt ⟶ Y)) j.n
  have mem (y : K) : y.val.toMul ≫ g ∈ deckSubgroup f := by
    rw [deck_at_origin,one_comp,Category.assoc,gf,comp_pow,Category.comp_id]
    exact congrArg Additive.toMul (show j.n • y.val = 0 from y.property)
  let r : K →+ Additive (deckSubgroup f) := AddMonoidHom.mk'
    (fun y => Additive.ofMul ⟨_,mem y⟩) (by
      intro a b
      apply Additive.toMul.injective
      apply Subtype.ext
      exact mul_comp a.val.toMul b.val.toMul g)
  apply character_bound r (fun z => classCharacter v Q j (t z))
    ((classCharacter_injective v Q j (SquareZero.odd_etale_reduced Y)).comp ti)
  intro z y hy
  have yg : y.val.toMul ≫ g = 1 :=
    congrArg (fun a : Additive (deckSubgroup f) => a.toMul.val) (show r y = 0 from hy)
  obtain ⟨x,hx⟩ := lift_proper_point f y.val.toMul
  have kill : j.n • Additive.ofMul x = 0 := by
    apply Additive.toMul.injective
    change x^j.n = 1
    rw [← hx,Category.assoc,fg,comp_pow,Category.comp_id] at yg
    exact yg
  let i : (Scheme.Modules.pullback f.left).obj (Q.rep (t z).val) ≅ P.rep 0 :=
    Q.comparison P f.left (E.cl z.val) ≪≫ eqToIso (congrArg P.rep (killed z))
  have h := DeckValue.atPoint.map (v := u) f i hx kill (classCharacter_value v Q j (t z) y)
  apply Additive.toMul.injective
  have w := classCharacter_value u P j 0 ⟨Additive.ofMul x,kill⟩
  rw [map_zero] at w
  exact h.unique w

end
end ACSP.Polarization

