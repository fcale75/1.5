import ACSP.AmpleCoverRR
import ACSP.DeckCharacterBound
import ACSP.OddEtaleReduced
import ACSP.IsogenyDescent
import ACSP.DeckPointTransfer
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

theorem odd_complement (f : X ⟶ Y) [IsMonHom f] [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (j : OddIndex) (e : j.n = degree f.left) :
    ∃ g : Y ⟶ X, IsMonHom g ∧ f ≫ g = (𝟙 X)^j.n ∧ g ≫ f = (𝟙 Y)^j.n := by
  have := PrimeProduct.commutes X 2
  have := finiteDeck f
  let u := (𝟙 X)^j.n
  have fixed (a : deckSubgroup f) : rightTranslate a.val ≫ u = u := by
    have kill : a.val^j.n = 1 := by
      rw [e,← deck_degree f]
      exact congrArg Subtype.val (pow_card_eq_one' (x := a))
    rw [show u = (𝟙 X)^j.n from rfl,comp_pow,Category.comp_id,rightTranslate,
      mul_pow,← comp_pow,kill,comp_one,_root_.mul_one]
  obtain ⟨v,hv⟩ := (coverTranslations f (Rigidity.fibres f)).descends u.left
    (fun a => congrArg Over.Hom.left (fixed a))
  have w : v ≫ X.hom = Y.hom := by
    apply (cancel_epi f.left).mp
    rw [← Category.assoc,hv,Over.w,Over.w]
  let g : Y ⟶ X := Over.homMk v w
  have fg : f ≫ g = (𝟙 X)^j.n := by ext1; exact hv
  refine ⟨g,hom_of_origin g ?_,fg,?_⟩
  · rw [← one_comp (f := f) (X := pt),Category.assoc,fg,comp_pow,Category.comp_id,one_pow]
  · apply proper_ext
    intro y
    obtain ⟨x,rfl⟩ := lift_proper_point f y
    rw [Category.assoc,← Category.assoc f,fg,pow_comp,Category.id_comp,Category.assoc,comp_pow,comp_pow,Category.comp_id,comp_pow]

theorem odd_factor_cover (f : X ⟶ Y) (g : Y ⟶ X) (j : OddIndex)
    (fg : f ≫ g = (𝟙 X)^j.n) (gf : g ≫ f = (𝟙 Y)^j.n) :
    IsFinite f.left ∧ Etale f.left ∧ Surjective f.left := by
  have := PrimeProduct.commutes X 2
  have := PrimeProduct.commutes Y 2
  have ex := SquareZero.odd_etale_reduced X
  have ey := SquareZero.odd_etale_reduced Y
  obtain ⟨fin,et⟩ := finite_etale_of_composites f g (fg.symm ▸ ex _ j.odd) (gf.symm ▸ ey _ j.odd)
  refine ⟨fin,et,?_⟩
  have h : Surjective (g ≫ f).left := by rw [gf]; exact (multiplication_cover ey j).2
  exact ⟨fun y => by obtain ⟨z,hz⟩ := (g ≫ f).left.surjective y; exact ⟨g.left z,hz⟩⟩

theorem dual_factor (f : X ⟶ Y) [IsMonHom f] (g : Y ⟶ X) [IsMonHom g] (n : ℕ)
    (eq : f ≫ g = (𝟙 X)^n) :
    E.dual D g ≫ D.dual E f = (𝟙 D.B)^n := by
  apply proper_ext
  intro x
  apply D.cl_injective
  rw [← Category.assoc,D.dual_eval,E.dual_eval,← P.pull_comp Q P,← Over.comp_left,eq,
    comp_pow,Category.comp_id]
  clear eq
  induction n with
  | zero => rw [pow_zero,P.at_one,pow_zero,D.cl_one]
  | succ n ih =>
    rw [pow_succ,S.universal.additive P S.double P (D.cl x) (D.fixed x),
      ih,show P.pullClass P (Over.Hom.left (𝟙 X)) (D.cl x) = D.cl x from P.pull_id _,
      pow_succ,cl_product]

end
end ACSP.Polarization

