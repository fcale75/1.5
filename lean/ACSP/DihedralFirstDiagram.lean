import ACSP.DihedralInjectiveImage

/-! # Lifts between short exact sequences over different spaces -/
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

structure Diagram (f : Y ⟶ X)
    (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X))
    (T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} Y)) where
  a : S.X₁ ⟶ (push f).obj T.X₁
  b : S.X₂ ⟶ (push f).obj T.X₂
  c : S.X₃ ⟶ (push f).obj T.X₃
  left : S.f ≫ b = a ≫ (push f).map T.f
  right : S.g ≫ c = b ≫ (push f).map T.g

abbrev resolution (F : TopCat.Sheaf AddCommGrpCat.{0} X) :=
  ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))

theorem res_exact (F : TopCat.Sheaf AddCommGrpCat.{0} X) : (resolution F).ShortExact := {
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι F)) }

def extend (ex : S.ShortExact) (a : S.X₁ ⟶ (push f).obj G) :
    Diagram f S (resolution G) := by
  have := ex.mono_f
  have := push_injective f
  let t := (push f).map (Injective.ι G)
  let b := Injective.factorThru (a ≫ t) S.f
  have hb : S.f ≫ b = a ≫ t := Injective.comp_factorThru _ _
  let w := (push f).map (resolution G).g
  have hz : S.f ≫ b ≫ w = 0 := by
    rw [← Category.assoc,hb,Category.assoc]
    have e : t ≫ w = 0 := by
      change (push f).map (resolution G).f ≫ (push f).map (resolution G).g = _
      rw [← Functor.map_comp,ShortComplex.zero,Functor.map_zero]
    rw [e,comp_zero]
  exact ⟨a,b,ex.gIsCokernel.desc (CokernelCofork.ofπ _ hz),hb,
    ex.gIsCokernel.fac _ WalkingParallelPair.one⟩

namespace Diagram
variable {f g}

def comp (u : Diagram f S T) (v : Diagram g T U) : Diagram (g ≫ f) S U where
  a := u.a ≫ (push f).map v.a
  b := u.b ≫ (push f).map v.b
  c := u.c ≫ (push f).map v.c
  left := by
    change S.f ≫ u.b ≫ (push f).map v.b = (u.a ≫ (push f).map v.a) ≫ (push f).map ((push g).map U.f)
    rw [← Category.assoc,u.left,Category.assoc,← Functor.map_comp,v.left,
      Functor.map_comp,Category.assoc]
  right := by
    change S.g ≫ u.c ≫ (push f).map v.c = (u.b ≫ (push f).map v.b) ≫ (push f).map ((push g).map U.g)
    rw [← Category.assoc,u.right,Category.assoc,← Functor.map_comp,v.right,
      Functor.map_comp,Category.assoc]

def vertical {T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (u : S ⟶ T) :
    Diagram (𝟙 X) S T := ⟨u.τ₁,u.τ₂,u.τ₃,u.comm₁₂.symm,u.comm₂₃.symm⟩

end Diagram
end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
