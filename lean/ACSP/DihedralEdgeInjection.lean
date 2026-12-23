import ACSP.DihedralEdgeKernel

/-! # Injectivity of the map from H¹ of a direct image -/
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


theorem edge_injective (f : Y ⟶ X) (G : TopCat.Sheaf AddCommGrpCat.{0} Y) :
    Function.Injective (pull f (𝟙 ((push f).obj G))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨s,rfl⟩ := onto _ x
  let e := res_exact ((push f).obj G)
  let d := res_exact G
  let u := extend f e (𝟙 ((push f).obj G))
  have h : boundary d (u.onTop s) = 0 := (pull_boundary u s).symm.trans hx
  obtain ⟨y,hy⟩ := ((wholeObject Y).connect_eq_zero d _).mp h
  let R := (resolution G).map (push f)
  let v : resolution ((push f).obj G) ⟶ R := ⟨u.a,u.b,u.c,u.left.symm,u.right.symm⟩
  have := d.mono_f
  have : (push f).IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f).isRightAdjoint
  have : Mono R.f := (push f).map_mono _
  have exactR : R.Exact :=
    d.exact.map_of_mono_of_preservesKernel (push f) inferInstance inferInstance
  have hs := factor_lift e exactR v s y hy
  let l := Diagram.vertical (factor e v)
  have w := natural l e (truncate_short (R := R)) s
  have z : boundary (truncate_short (R := R)) (l.onTop s) = 0 :=
    ((wholeObject X).connect_eq_zero _ _).mpr ⟨y,hs⟩
  exact (pull_id _).symm.trans (w.trans z)

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
