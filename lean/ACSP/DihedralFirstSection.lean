import ACSP.DihedralFirstDiagram

/-! # Representatives by sections and independence of a lift -/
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

local instance extFirst (X : TopCat.{0}) :
    HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} X) := HasExt.standard _

abbrev first (F : TopCat.Sheaf AddCommGrpCat.{0} X) := Ext.{1} (wholeObject X).A F 1
abbrev sections (F : TopCat.Sheaf AddCommGrpCat.{0} X) := F.obj.obj (.op ⊤)
abbrev boundary (e : S.ShortExact) := (wholeObject X).connect e

theorem onto (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    Function.Surjective (boundary (res_exact F)) := by
  have : TopCat.Sheaf.IsFlasque (resolution F).X₂ := injective_flasque (Injective.under F)
  exact (wholeObject X).connect_onto _

variable {f}
namespace Diagram

def onTop (u : Diagram f S T) : sections S.X₃ →+ sections T.X₃ :=
  AddMonoidHom.mk' (fun x => u.c.hom.app (.op ⊤) x) (fun x y => map_add _ x y)

theorem kernel (u : Diagram f S T) (e : S.ShortExact) (d : T.ShortExact) :
    (boundary e).ker ≤ ((boundary d).comp u.onTop).ker := by
  intro x hx
  obtain ⟨y,rfl⟩ := ((wholeObject X).connect_eq_zero e x).mp hx
  apply ((wholeObject Y).connect_eq_zero d _).mpr
  refine ⟨u.b.hom.app (.op ⊤) y,?_⟩
  exact congrArg (fun b => b.hom.app (.op ⊤) y) u.right.symm

theorem difference (u v : Diagram f S T) (e : S.ShortExact) (eq : u.a = v.a) :
    ∃ h : S.X₃ ⟶ (push f).obj T.X₂, u.c - v.c = h ≫ (push f).map T.g := by
  have hz : S.f ≫ (u.b - v.b) = 0 := by
    rw [Preadditive.comp_sub,u.left,v.left,eq,sub_self]
  let h := e.gIsCokernel.desc (CokernelCofork.ofπ _ hz)
  have fac : S.g ≫ h = u.b - v.b := e.gIsCokernel.fac _ WalkingParallelPair.one
  have := e.epi_g
  refine ⟨h,(cancel_epi S.g).mp ?_⟩
  rw [Preadditive.comp_sub,u.right,v.right,← Category.assoc,fac,Preadditive.sub_comp]

theorem independent (u v : Diagram f S T) (e : S.ShortExact) (d : T.ShortExact)
    (eq : u.a = v.a) (x : sections S.X₃) :
    boundary d (u.onTop x) = boundary d (v.onTop x) := by
  obtain ⟨h,hh⟩ := u.difference v e eq
  rw [← sub_eq_zero,← map_sub]
  apply ((wholeObject Y).connect_eq_zero d _).mpr
  exact ⟨h.hom.app (.op ⊤) x,congrArg (fun b => b.hom.app (.op ⊤) x) hh.symm⟩

end Diagram
end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
