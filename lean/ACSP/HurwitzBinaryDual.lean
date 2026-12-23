import ACSP.HurwitzThreeBound
import ACSP.CubicDescent
import Mathlib.GroupTheory.Schreier
import Mathlib.Algebra.Module.ZMod

/-!
# Characters of a finite index subgroup

The elementary abelian quotient dual to the binary characters
can be used without constructing generators for the level. Every
linear form on the binary characters is evaluation at an element
of the group.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Words CubicDescent groupCohomology
noncomputable section
variable {k N : Type} [Field k] [Group N]

abbrev Space (k N : Type) [Field k] [Group N] := Additive N →+ k

theorem finite [Group.FG N] : FiniteDimensional k (Space k N) := by
  obtain ⟨s,hs,fs⟩ := AddGroup.fg_iff.mp (inferInstance : AddGroup.FG (Additive N))
  let : Finite s := fs
  let u : Space k N →ₗ[k] (s → k) := {
    toFun := fun f x => f x.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply Module.Finite.of_injective u
  intro f g e
  exact AddMonoidHom.eq_of_eqOn_dense hs (fun x hx => congrFun e ⟨x,hx⟩)

theorem hurwitz_fg : Group.FG H :=
  Group.fg_iff.mpr ⟨_,PresentedGroup.closure_range_of _,Set.finite_range _⟩

theorem level_finite (N : Subgroup H) [N.FiniteIndex] : FiniteDimensional k (Space k N) := by
  let := hurwitz_fg
  exact finite

def binaryEval (N : Type) [Group N] : Additive N →+ Dual F (Characters N) :=
  AddMonoidHom.mk' (fun n => {
    toFun := fun c => c n
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }) (fun x y => LinearMap.ext fun c => map_add c x y)

theorem eval_onto [FiniteDimensional F (Characters N)] : Function.Surjective (binaryEval N) := by
  let U := AddSubgroup.toZModSubmodule 2 (binaryEval N).range
  have full : U = ⊤ := by
    by_contra ne
    obtain ⟨l,nonzero,ann⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ne)
    obtain ⟨f,rfl⟩ := (evalEquiv F (Characters N)).surjective l
    have z : f = 0 := by
      apply AddMonoidHom.ext
      intro n
      have h : binaryEval N n ∈ U := ⟨n,rfl⟩
      exact LinearMap.mem_ker.mp (ann h)
    exact nonzero (by rw [z,map_zero])
  intro u
  have m : u ∈ U := by rw [full]; trivial
  exact m

end
end ACSP.Hurwitz.LevelSpace
