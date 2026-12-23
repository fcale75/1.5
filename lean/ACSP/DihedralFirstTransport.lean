import ACSP.DihedralFirstSection

/-! # Contravariant pullback on H¹ over any continuous map -/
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

def pull (f : Y ⟶ X) (a : F ⟶ (push f).obj G) : first F →+ first G :=
  (boundary (res_exact F)).liftOfSurjective (onto F)
    ⟨(boundary (res_exact G)).comp (extend f (res_exact F) a).onTop,
      (extend f (res_exact F) a).kernel (res_exact F) (res_exact G)⟩

theorem pull_boundary (u : Diagram f (resolution F) (resolution G))
    (x : sections (resolution F).X₃) :
    pull f u.a (boundary (res_exact F) x) = boundary (res_exact G) (u.onTop x) := by
  rw [pull,AddMonoidHom.liftOfRightInverse_comp_apply]
  exact (extend f (res_exact F) u.a).independent u (res_exact F) (res_exact G) rfl x

theorem pull_comp (a : F ⟶ (push f).obj G) (b : G ⟶ (push g).obj H) (x : first F) :
    pull (g ≫ f) (a ≫ (push f).map b) x = pull g b (pull f a x) := by
  obtain ⟨v,rfl⟩ := onto F x
  let u := extend f (res_exact F) a
  let w := extend g (res_exact G) b
  exact (pull_boundary (u.comp w) v).trans
    ((congrArg (pull g b) (pull_boundary u v)).trans (pull_boundary w (u.onTop v))).symm

theorem pull_vertical {G : TopCat.Sheaf AddCommGrpCat.{0} X} (a : F ⟶ G) (x : first F) :
    pull (𝟙 X) a x = x.comp (Ext.mk₀ a) (add_zero 1) := by
  obtain ⟨v,rfl⟩ := onto F x
  let u := extend (𝟙 X) (res_exact F) a
  let w : resolution F ⟶ resolution G := ⟨u.a,u.b,u.c,u.left.symm,u.right.symm⟩
  refine (pull_boundary u v).trans ?_
  obtain ⟨l,rfl⟩ := ((wholeObject X).eval (resolution F).X₃).surjective v
  change boundary (res_exact G) (w.τ₃.hom.app (.op ⊤) _) =
    (boundary (res_exact F) _).comp (Ext.mk₀ w.τ₁) (add_zero 1)
  rw [← (wholeObject X).natural]
  change (Ext.mk₀ (((wholeObject X).eval (resolution G).X₃).symm _)).comp
      (res_exact G).extClass (zero_add 1) =
    ((Ext.mk₀ (((wholeObject X).eval (resolution F).X₃).symm _)).comp
      (res_exact F).extClass (zero_add 1)).comp (Ext.mk₀ w.τ₁) (add_zero 1)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [Ext.comp_assoc_of_third_deg_zero,(res_exact F).extClass_naturality (res_exact G) w,
    Ext.mk₀_comp_mk₀_assoc]

theorem pull_id (x : first F) : pull (𝟙 X) (𝟙 F) x = x := by
  rw [pull_vertical,Ext.comp_mk₀_id]

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
