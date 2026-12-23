import DualInvariance
import DualAssembly
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualTorsion
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rigid
import ACSP.ProperAxisRigidity

/-! # The effect of doubling on invariant and on symmetric classes -/
namespace ACSP.PicardDual
open AlgebraicGeometry CategoryTheory MonObj
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open ACSP.Polarization Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2000000
attribute [local implicit_reducible] AGp.over
variable {k : Type} [Field k] {A D : AGp (Sp k)}
    {p : AGp.Bi A D}
local notation "pt" => Over.mk (𝟙 (Sp k))
open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods


theorem polar_vanish [IsAlgClosed k] (h : IsDual A D p) (q : A.alg.X.Pic)
    (inv : ∀ t : pt ⟶ A.over, (rightTranslate t).left.picMap q = q)
    {g : A ⟶ D} (eq : PolarEquation p q g) : g = 0 := by
  have : IsProper A.over.hom := h.left.proper
  have : AlgebraicGeometry.IsIntegral A.over.left := integral h.left
  have : IsProper D.over.hom := h.right.proper
  apply asOver_injective
  apply Rigidity.ext_on_points isOpen_univ dense_univ
  intro t _
  apply Additive.ofMul.injective
  apply eval_injective h.rep
  change (atPt A.alg (t ≫ g.asOver)).picMap p =
    (atPt A.alg (t ≫ (0 : A ⟶ D).asOver)).picMap p
  rw [atPoint,atPoint]
  have m (u : A ⟶ D) : sectionOf (t ≫ u.asOver) = Sec.map u (sectionOf t) := by
    ext1
    rfl
  rw [m,m,Sec.map_zeroHom,h.bi_core.row_zero,Bi.row]
  let y := Sec.res A.alg.π (sectionOf t)
  have em : Sec.res A.alg.π (Sec.map g (sectionOf t)) = Sec.map g y := by
    ext1
    exact (Category.assoc _ _ _).symm
  rw [em,eq]
  have z : y.hom.picMap q = 0 := by
    change (A.alg.π ≫ t.left).picMap q = 0
    rw [← Scheme.Hom.picMap_picMap,show t.left.picMap q = 0 from
      (Sp k).pic_subsingleton.elim _ _,map_zero]
  rw [z,sub_zero,sub_eq_zero,Sec.identity_hom,Scheme.Hom.id_picMap]
  exact inv t

theorem twice_fixed [IsAlgClosed k] (h : IsDual A D p) (q : A.alg.X.Pic)
    (inv : ∀ t : pt ⟶ A.over, (rightTranslate t).left.picMap q = q) :
    ((2:ℕ) • 𝟙 A).alg.hom.picMap q = (2:ℕ) • q := by
  obtain ⟨g,eq⟩ := Bi.Rep.polar h.rep h.left q
  have u := eq (Sec.identity A) (Sec.identity A)
  rw [polar_vanish h q inv eq, Sec.map_zeroHom, h.bi_core.zero_right, ← two_nsmul,
    ← Sec.map_id (Sec.identity A), ← Sec.map_nsmulHom, Sec.map_id, Sec.map_hom,
    Sec.identity_hom, Category.id_comp,Scheme.Hom.id_picMap,AddMonoidHom.id_apply] at u
  rw [sub_sub,← two_nsmul] at u
  exact sub_eq_zero.mp u.symm

theorem symmetric_ample (h : IsDual A D p) :
    ∃ H : A.alg.X.Line, H.IsAmple ∧
      ((2:ℕ) • 𝟙 A).alg.hom.picMap (A.alg.X.pic H) = (4:ℕ) • A.alg.X.pic H := by
  obtain ⟨L,hl⟩ := h.left.ample_exists
  have : IsIso (-𝟙 A) := ⟨-𝟙 A,by simp,by simp⟩
  let H := L * (-𝟙 A).alg.hom.lineMap L
  refine ⟨H,hl.mul (hl.pull_affine _),?_⟩
  have sy : (-𝟙 A).alg.hom.picMap (A.alg.X.pic H) = A.alg.X.pic H := by
    unfold H
    rw [Scheme.pic_mul,← Scheme.Hom.picMap_pic,map_add,Scheme.Hom.picMap_picMap,
      show (-𝟙 A).alg.hom ≫ (-𝟙 A).alg.hom = 𝟙 _ by
        simpa only [AGp.comp_alg, SFT.comp_hom, AGp.id_alg, SFT.id_hom] using
          congrArg (fun g : A ⟶ A => g.alg.hom) (show (-𝟙 A) ≫ (-𝟙 A) = 𝟙 A by simp),
      Scheme.Hom.id_picMap,AddMonoidHom.id_apply,add_comm]
  obtain ⟨g,eq⟩ := Bi.Rep.polar h.rep h.left (A.alg.X.pic H)
  have u := eq.cube h.bi_core (Sec.identity A) (Sec.identity A)
  have n : -Sec.identity A = Sec.map (-𝟙 A) (Sec.identity A) := by
    rw [Sec.map_negHom,Sec.map_id]
  rw [sub_self,picMap_zero,add_zero,n,← two_nsmul,
    ← Sec.map_id (Sec.identity A), ← Sec.map_nsmulHom, Sec.map_id, Sec.map_hom,
    Sec.map_hom,Sec.identity_hom, Category.id_comp,Category.id_comp,sy,
    Scheme.Hom.id_picMap,AddMonoidHom.id_apply] at u
  rw [u]
  abel

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.twice_fixed
#print axioms ACSP.PicardDual.symmetric_ample
