import ACSP.TranslationPullClass
import ACSP.HamiltonPoincareClass

/-! # Pullback of symmetric squares from pullback on the dual

Differences of translates give the associated homomorphism.
The discrepancy between the two symmetric classes has order dividing two. -/
namespace ACSP.Arithmetic.HamiltonSplit.Picard
open Hermitian.QuaternionModel.Hamilton Inversion AlgebraicGeometry CategoryTheory
open ProjectivePair.Cech LocalFrameMap OddCohomology
open scoped Quaternion Matrix CategoryTheory.MonObj
noncomputable section
variable {I J k X X₁ H P : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup X] [AddCommGroup X₁] [AddCommGroup H] [AddCommGroup P]
    {O : Subring (Matrix (I × J) (I × J) Rational)}
    {mat : H →+ Matrix (I × J) (I × J) Rational}
    (C : Picard O P mat) {ev : H →+ (X →+ X₁)} (faith : Function.Injective ev)
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsReduced Y.left]
    {v : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)}
    {E : P → Y.left.Modules} {embed : X₁ →+ P} (inj : Function.Injective embed)
    (reps : PicardRepresentatives v E C.inv (fun a => embed.comp (ev (C.hom a))))
    (onto : ∀ L : Y.left.Modules, locallyFreeOne L → ∃ x, Nonempty (L ≅ E x))
    (u : O) (f : Y ⟶ Y) (g : X →+ X) (t : X₁ →+ X₁)
    (act : ∀ x, v (.ofAdd x) ≫ f = v (.ofAdd (g x)))
    (comp : ∀ a x, ev (C.hom (C.pull u a)) x = t (ev (C.hom a) (g x)))
local notation "P₁" => reps.system onto
local notation "up" => PicardSystem.pullClass P₁ P₁ f.left
variable (dual : ∀ y, PicardSystem.pullClass (reps.system onto) (reps.system onto) f.left (embed y) = embed (t y))
set_option maxHeartbeats 550000


include act inj dual faith comp
theorem symmetric_twice (a : P) (sym : C.inv a = a) :
    (up) (a+a) = C.pull u (a+a) := by
  have : IsMonHom f := SquareZero.hom_of_labels v v f g act
  have e : C.hom ((up) a) = C.hom (C.pull u a) := by
    refine faith (AddMonoidHom.ext fun x => inj ?_)
    have eq := reps.translation_pull onto f a x (g x) (act x)
    simp only [AddMonoidHom.comp_apply] at eq
    rw [eq]
    rw [comp]
    exact dual (ev (C.hom a) (g x))
  let x := (up) a - C.pull u a
  have zero : C.hom x = 0 := by
    unfold x
    rw [map_sub,e,sub_self]
  have fixed : C.inv x = x := by
    unfold x
    rw [map_sub,reps.inverse_pull onto f,C.comm,sym]
  have kill : x+x = 0 := neg_eq_iff_add_eq_zero.mp ((C.negate x zero).symm.trans fixed)
  rw [map_add,map_add]
  exact sub_eq_zero.mp (by rw [add_sub_add_comm]; exact kill)

end
end ACSP.Arithmetic.HamiltonSplit.Picard


