import ACSP.UniversalTranslationTest
import ACSP.LineHomEvaluation
import ACSP.StabilizerTwist

/-! # Comparing the pointwise test with the usual translation stabilizer -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X P T U : Over (Spec (CommRingCat.of k))}
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable [GrpObj X] [IsCommMonObj X] (R : PicardSystem X.left A) (a : A)
    (D : PicardSystem T.left B) (E : PicardSystem (X ⨯ T).left C) (x : T ⟶ X)

theorem base_twist :
    let p := (prod.fst : X ⨯ T ⟶ X)
    let q := (prod.snd : X ⨯ T ⟶ T)
    stabilizes R a x ↔ ∃ d : B, R.pullClass E (p * (q ≫ x)).left a -
      R.pullClass E p.left a = D.pullClass E q.left d := by
  intro p q
  constructor
  · intro h
    refine ⟨R.pullClass D x.left a - R.pullClass D (1 : T ⟶ X).left a,?_⟩
    have e := h _ E q p 1
    rw [_root_.mul_comm,_root_.mul_one] at e
    rw [e,map_sub,← R.pull_comp,← R.pull_comp,← Over.comp_left,← Over.comp_left,comp_one]
  rintro ⟨d,hd⟩ U G gg V u v w
  have aux (z : U ⟶ X) : R.pullClass V ((u ≫ x) * z).left a -
      R.pullClass V z.left a = D.pullClass V u.left d := by
    have e := congrArg (E.pullClass V (prod.lift z u).left) hd
    rw [map_sub,← R.pull_comp,← R.pull_comp,← D.pull_comp,← Over.comp_left,
      ← Over.comp_left,← Over.comp_left,comp_mul] at e
    unfold p q at e
    rw [prod.lift_fst,prod.lift_snd,← Category.assoc,prod.lift_snd,_root_.mul_comm] at e
    exact e
  exact (aux v).trans (aux w).symm

theorem kernel_identity :
    Inversion.translationKernel (R.rep a) (𝟙 X) ↔
      ∀ {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ X), stabilizes R a x → x = 1 := by
  constructor
  · intro h T x hx
    obtain ⟨B,b,⟨D⟩⟩ := LineHom.picardGroupFunctor.classes T.left
    obtain ⟨C,c,⟨E⟩⟩ := LineHom.picardGroupFunctor.classes (X ⨯ T).left
    obtain ⟨d,hd⟩ := (base_twist R a D E x).mp hx
    rw [← Category.comp_id x]
    apply (h D E x).mpr
    exact ⟨_,d,⟨R.comparison E (prod.fst : X ⨯ T ⟶ X).left a⟩,
      (R.pull_iff E _ _ _).mp (sub_eq_iff_eq_add'.mp hd)⟩
  intro h T B C gb gc D E x p q
  rw [Category.comp_id]
  constructor
  · rintro rfl
    refine ⟨_,0,⟨R.comparison E p.left a⟩,?_⟩
    rw [comp_one,_root_.mul_one,map_zero,add_zero]
    exact ⟨R.comparison E p.left a⟩
  rintro ⟨b,d,i,j⟩
  apply h x
  apply (base_twist R a D E x).mpr
  refine ⟨d,?_⟩
  rw [(R.pull_iff E _ _ _).mpr i,(R.pull_iff E _ _ _).mpr j,add_sub_cancel_left]

end
end ACSP.Polarization
