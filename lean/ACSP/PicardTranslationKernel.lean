import ACSP.ClosedDual

/-! # Which translations fix a relative Picard class?

For every test scheme T we compare the two classes on X × T modulo classes
from T.  This measures the whole kernel, including its infinitesimal points. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
variable {k A B D E : Type} [Field k] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [AddCommGroup E]
    {X Y T : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (H : Poincare X) (P : PicardSystem X.left A) (Q : PicardSystem (X ⨯ X).left B)
    (φ : X ⟶ Y) [IsMonHom φ] (j : Y ⟶ H.parameter) (a : A)
    (h : Classifies H.bundle P Q (translationFamily P Q a) (φ ≫ j))
    (U : PicardSystem T.left D) (V : PicardSystem (X ⨯ T).left E)
local notation "p" => (prod.fst : X ⨯ T ⟶ X)
local notation "q" => (prod.snd : X ⨯ T ⟶ T)
set_option maxHeartbeats 3000000

def translationDifference (a : A) (x : T ⟶ X) : E :=
  P.pullClass V (p * (q ≫ x)).left a - P.pullClass V (p).left a

include h in
omit [GrpObj Y] [IsMonHom φ] in
theorem difference_classifies (x : T ⟶ X) :
    Classifies H.bundle U V (translationDifference P V a x) ((x ≫ φ) ≫ j) := by
  have t := h.change_base U V x
  rw [translationFamily,map_sub,← P.pull_comp Q V,← P.pull_comp Q V,
    ← Over.comp_left,← Over.comp_left,comp_mul,prod.map_fst,prod.map_snd,Category.comp_id,
    ← Category.assoc x] at t
  exact t

omit [GrpObj X] in
theorem Classifies.subtract_base {Z : Over (Spec (CommRingCat.of k))}
    {L : (X ⨯ Z).left.Modules} {c : E} {f : T ⟶ Z}
    (hf : Classifies L U V c f) (d : D) :
    Classifies L U V (c - U.pullClass V (q).left d) f := by
  obtain ⟨b,hb⟩ := hf
  refine ⟨b-d,?_⟩
  rw [map_sub,show c - U.pullClass V (q).left d -
    (U.pullClass V (q).left b - U.pullClass V (q).left d) = c - U.pullClass V (q).left b by abel]
  exact hb

include h in
theorem kernel_iff_difference [Mono j.left] (x : T ⟶ X) :
    x ≫ φ = 1 ↔ ∃ d, translationDifference P V a x = U.pullClass V (q).left d := by
  have hx := difference_classifies H P Q φ j a h U V x
  have hz := difference_classifies H P Q φ j a h U V (1 : T ⟶ X)
  rw [translationDifference,comp_one,_root_.mul_one,sub_self,one_comp] at hz
  constructor
  · intro e
    rw [e] at hx
    exact hx.vertical hz
  rintro ⟨d,eq⟩
  have hs := Classifies.subtract_base U V hx d
  rw [eq,sub_self] at hs
  have he := (H.universal U V 0).unique hs hz
  ext1
  exact (cancel_mono j.left).mp (congrArg Over.Hom.left he)

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
