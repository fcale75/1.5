import ACSP.DihedralFirstTransport

/-! # Naturality of the connecting homomorphism across a change of space -/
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

def intoResolution (e : S.ShortExact) : Diagram (𝟙 X) S (resolution S.X₁) :=
  extend (𝟙 X) e (𝟙 S.X₁)

theorem represent (e : S.ShortExact) (x : sections S.X₃) :
    boundary (res_exact S.X₁) ((intoResolution e).onTop x) = boundary e x := by
  let u := intoResolution e
  let w : S ⟶ resolution S.X₁ := ⟨u.a,u.b,u.c,u.left.symm,u.right.symm⟩
  obtain ⟨l,rfl⟩ := ((wholeObject X).eval S.X₃).surjective x
  change boundary _ (w.τ₃.hom.app (.op ⊤) _) = _
  rw [← (wholeObject X).natural]
  change (Ext.mk₀ (((wholeObject X).eval (resolution S.X₁).X₃).symm _)).comp
      (res_exact S.X₁).extClass (zero_add 1) =
    (Ext.mk₀ (((wholeObject X).eval S.X₃).symm _)).comp e.extClass (zero_add 1)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,← Ext.mk₀_comp_mk₀_assoc,
    ← e.extClass_naturality (res_exact S.X₁) w,show w.τ₁ = 𝟙 _ from rfl,Ext.comp_mk₀_id]

theorem natural (u : Diagram f S T) (e : S.ShortExact) (d : T.ShortExact)
    (x : sections S.X₃) :
    pull f u.a (boundary e x) = boundary d (u.onTop x) := by
  let v := extend f (res_exact S.X₁) u.a
  let a : Diagram f S (resolution T.X₁) := (intoResolution e).comp v
  let b : Diagram f S (resolution T.X₁) := u.comp (intoResolution d)
  have h : a.a = b.a := by
    change 𝟙 S.X₁ ≫ u.a = u.a ≫ (push f).map (𝟙 T.X₁)
    rw [CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
  rw [← represent e,← represent d]
  exact (pull_boundary v _).trans (a.independent b e (res_exact T.X₁) h x)

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
