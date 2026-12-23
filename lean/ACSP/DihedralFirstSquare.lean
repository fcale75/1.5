import ACSP.DihedralFirstNaturality

/-! # Change of coefficients before and after pullback -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
noncomputable section
set_option maxHeartbeats 1800000
variable {X Y Z : TopCat.{0}}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X} {G : TopCat.Sheaf AddCommGrpCat.{0} Y}
    {H : TopCat.Sheaf AddCommGrpCat.{0} Z}
    (f : Y ⟶ X) (g : Z ⟶ Y)

variable {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
    {T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} Y)}
    {U : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} Z)}

attribute [local instance] extFirst
variable {f g}

theorem pull_pre {F' : TopCat.Sheaf AddCommGrpCat.{0} X}
    (l : F' ⟶ F) (a : F ⟶ (push f).obj G) (x : first F') :
    pull f (l ≫ a) x = pull f a (x.comp (Ext.mk₀ l) (add_zero 1)) := by
  rw [← pull_vertical]
  exact pull_comp (f := 𝟙 X) (g := f) l a x

theorem pull_post {G' : TopCat.Sheaf AddCommGrpCat.{0} Y}
    (a : F ⟶ (push f).obj G) (r : G ⟶ G') (x : first F) :
    pull f (a ≫ (push f).map r) x = (pull f a x).comp (Ext.mk₀ r) (add_zero 1) := by
  rw [← pull_vertical]
  exact pull_comp (f := f) (g := 𝟙 Y) a r x

theorem pull_square {F' : TopCat.Sheaf AddCommGrpCat.{0} X}
    {G' : TopCat.Sheaf AddCommGrpCat.{0} Y}
    (l : F' ⟶ F) (r : G' ⟶ G) (a : F ⟶ (push f).obj G) (b : F' ⟶ (push f).obj G')
    (h : l ≫ a = b ≫ (push f).map r) (x : first F') :
    pull f a (x.comp (Ext.mk₀ l) (add_zero 1)) = (pull f b x).comp (Ext.mk₀ r) (add_zero 1) := by
  rw [← pull_pre,h,pull_post]

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
