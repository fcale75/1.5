import ACSP.DihedralEdgeInjection

/-! # Split injectivity on sheaves implies injectivity on first cohomology -/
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


theorem split_injection (a : F ⟶ (push f).obj G) (b : (push f).obj G ⟶ F)
    (h : a ≫ b = 𝟙 F) : Function.Injective (pull f a) := by
  have comp (x : first F) :
      pull f (𝟙 ((push f).obj G)) (pull (𝟙 X) a x) = pull f a x := by
    have w := pull_comp (f := 𝟙 X) (g := f) a (𝟙 ((push f).obj G)) x
    rw [CategoryTheory.Functor.map_id] at w
    exact w.symm.trans (congrArg (fun t => pull f t x) (Category.comp_id a))
  intro x y eq
  rw [← comp,← comp] at eq
  have s := edge_injective f G eq
  have r (t : first F) : pull (𝟙 X) b (pull (𝟙 X) a t) = t := by
    rw [pull_vertical,pull_vertical,Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀,h,Ext.comp_mk₀_id]
  exact (r x).symm.trans ((congrArg (pull (𝟙 X) b) s).trans (r y))

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
