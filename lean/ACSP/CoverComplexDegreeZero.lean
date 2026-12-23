import ACSP.CoverComplexGlobals
import ACSP.FiniteModuloInjective

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [DecidableEq ι]
    (p : X ⟶ Spec (CommRingCat.of k)) (W : ι → X.Opens) (M : X.Modules)

variable [CharP k 2]

theorem aug_cycle (z : Sections p M ⊤) : aug p W M z ∈ cycles p W M 1 := by
  let y : family p W M := fun J => if J.card = 0 then restrict p M le_top z else 0
  have hy : y ∈ faces p W M 0 := fun _ g => ite_eq_right g
  have eq : aug p W M z = diff p W M y := by
    funext J
    by_cases e : J.card = 1
    · rw [aug_apply p W M z _ e]
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp e
      change _ = ∑ j ∈ ({i} : Finset ι), entry p W M y _
        (patch_anti W (Finset.erase_subset j _))
      rw [Finset.sum_singleton]
      unfold entry y
      simp only [Finset.erase_singleton,Finset.card_empty,ite_true,restrict_trans]
    · rw [aug_faces p W M z J e,diff_faces p W M 0 hy J e]
  exact ⟨aug_faces p W M z,show diff p W M _ = 0 by rw [eq,square]⟩

theorem finite_global (h : finite p W M 0) (cov : LineAtlas.Covers W) :
    Module.Finite k (Sections p M ⊤) := by
  unfold finite at h
  rw [ite_eq_left rfl] at h
  have fg : (LinearMap.range (aug p W M)).FG :=
    h.bottom.of_le (by rintro _ ⟨z,rfl⟩; exact aug_cycle p W M z)
  have := Module.Finite.of_fg fg
  exact Module.Finite.of_injective (aug p W M).rangeRestrict (fun _ _ e =>
    aug_injective p W M cov (congrArg Subtype.val e))

end
end ACSP.Polarization.Finiteness.CoverComplex
