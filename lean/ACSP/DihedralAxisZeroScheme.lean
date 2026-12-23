import ACSP.DihedralDivisorIsomorphism
import ACSP.DihedralSurfaceDivisor

/-! # The first axis is the zero scheme of the section pulled back from the second factor -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
namespace CurveSquare
variable (E : Over (Spec (CommRingCat.of k))) [GrpObj E]
local notation "p₁" => (prod.fst : E ⨯ E ⟶ E)
local notation "p₂" => (prod.snd : E ⨯ E ⟶ E)
open SectionDivisor FirstPull

theorem over_origin {Z : Over (Spec (CommRingCat.of k))} (t : Z ⟶ E) :
    (∃ u, u ≫ identityPoint E = t.left) ↔ t = 1 := by
  have e : toBase Z ≫ (1 : pt ⟶ E) = 1 := comp_one _
  constructor
  · rintro ⟨u,hu⟩
    have eq : Z.hom = u := by
      rw [← Over.w t,← hu,Category.assoc,identityPoint_over,Category.comp_id]
    rw [← e]
    ext1
    change t.left = Z.hom ≫ identityPoint E
    rw [eq,hu]
  intro h
  exact ⟨Z.hom,congrArg Over.Hom.left (e.trans h.symm)⟩

theorem axis_iff {Z : Scheme.{0}} (t : Z ⟶ (E ⨯ E).left) :
    (∃ u, u ≫ identityPoint E = t ≫ (p₂).left) ↔
      ∃ u, u ≫ (xAxis E).left = t := by
  let v : Over.mk (t ≫ (E ⨯ E).hom) ⟶ E ⨯ E := Over.homMk t rfl
  rw [show (∃ u, u ≫ identityPoint E = t ≫ (p₂).left) ↔ v ≫ p₂ = 1 from
    over_origin E (v ≫ p₂)]
  constructor
  · intro h
    have e : (v ≫ p₁) ≫ xAxis E = v := by
      apply prod.hom_ext
      · rw [Category.assoc,xAxis,prod.lift_fst,Category.comp_id]
      rw [Category.assoc,xAxis,prod.lift_snd,comp_one,h]
    exact ⟨_,congrArg Over.Hom.left e⟩
  rintro ⟨u,hu⟩
  let w : Over.mk (t ≫ (E ⨯ E).hom) ⟶ E := Over.homMk u (by
    rw [← hu,Category.assoc,Over.w]; rfl)
  have eq : w ≫ xAxis E = v := Over.OverMorphism.ext hu
  rw [← eq,Category.assoc,xAxis,prod.lift_snd,comp_one]

theorem axis_cut {L : E.left.Modules} {M : (E ⨯ E).left.Modules}
    (i : (Scheme.Modules.pullback (p₂).left).obj L ≅ M) {s : Γ(L,⊤)}
    (cut : CutsOut s (identityPoint E)) :
    CutsOut (L := M) ((alongSection i).app ⊤ s) (xAxis E).left := by
  intro Z t
  rw [composite_zero i s t,cut,axis_iff]

end CurveSquare
end
end ACSP.Arithmetic.Dihedral
