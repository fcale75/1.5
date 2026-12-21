import ACSP.DeckReflectGlobal
import ACSP.DeckCharacter
import ACSP.DeckPointTransfer
import ACSP.LineBundleSections
import ACSP.OddTorsionQuotient
import ACSP.OddMultiplicationCover

/-! # Descent characters for classes trivialized by odd multiplication -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap OddCohomology
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k G C : Type} [Field k] [AddCommGroup G] [AddCommGroup C]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    (v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (P : PicardSystem X.left C) (j : OddIndex)
set_option maxHeartbeats 1800000
local notation "F" => ((𝟙 X)^j.n)
local notation "K" => killedBy G j.n
local notation "p" => X.hom

omit [GrpObj X] in
theorem unit_section : ∃ s : Γ(P.rep 0,⊤), LocalFrameMap.FrameOn (P.rep 0) ⊤ s := by
  have free : locallyFreeOne (functions X.left) :=
    fun _ => ⟨⊤,trivial,_,functions_frame _⟩
  obtain ⟨a,⟨i⟩⟩ := P.onto _ free
  have t := frame_iso i (functions_frame ⊤)
  exact (P.zero_of_frame t) ▸ (show ∃ s, LocalFrameMap.FrameOn (P.rep a) ⊤ s from ⟨_,t⟩)

abbrev killedClasses := (P.pullClass P (times X j)).ker

def smallMotions : Motions p (Multiplicative K) where
  move x := (rightTranslate (v (.ofAdd x.toAdd.val))).left
  over _ := Over.w _
  one := by
    change (rightTranslate (v 1)).left = _
    rw [map_one,translate_one]
    rfl
  mul x y := by
    change (rightTranslate (v ((.ofAdd x.toAdd.val) * (.ofAdd y.toAdd.val)))).left = _
    rw [map_mul,translate_mul]
    rfl

variable [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

omit [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem small_fixed (g : Multiplicative K) :
    (smallMotions v j).move g ≫ times X j = times X j :=
  DeckValue.fixed v g.toAdd.property

theorem exists_character (a : P.killedClasses j) :
    ∃ χ : (K) →+ Additive kˣ, ∀ x : K,
      DeckValue.atPoint v j (P.rep a.val) x.val (χ x).toMul := by
  obtain ⟨s,hs⟩ := P.unit_section
  have h : P.pullClass P (times X j) a.val = 0 := a.property
  obtain ⟨e⟩ := (P.pull_iff P _ _ _).mp h
  have fr := frame_iso e.symm hs
  let r := identity_rat (X := X)
  let χ := DeckValue.character r (Over.w (F)) (P.line a.val) _ fr (smallMotions v j) (small_fixed v j)
  exact ⟨χ.toAdditive,fun x => ⟨small_fixed v j (.ofAdd x),
    DeckValue.character_value r (Over.w (F)) (P.line a.val) _ fr
      (smallMotions v j) (small_fixed v j) (.ofAdd x)⟩⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
