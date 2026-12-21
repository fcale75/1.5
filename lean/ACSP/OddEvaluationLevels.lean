import ACSP.OddEvaluationLimit

/-! # Recovering each finite evaluation sequence inside the direct limit -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 800000

namespace OddCohomology
open scoped Classical

variable [CharP k 2] {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    (L : X.left.Modules) (van : ∀ j : OddIndex, affineAcyclic (bundle L j))

namespace PointedTower
variable {D L van} (U : PointedTower D L van)

abbrev part (j : OddIndex) := (space D L van j).comap U.project

theorem insert_mem (j : OddIndex) (x : U.middle j) : U.insert j x ∈ U.part j := by
  rw [Submodule.mem_comap,U.project_insert]
  exact ⟨_,rfl⟩

theorem range_insert (j : OddIndex) : (U.insert j).range = U.part j := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact U.insert_mem j x
  intro z hz
  obtain ⟨x,hx⟩ := (show U.project z ∈ space D L van j from hz)
  obtain ⟨y,rfl⟩ := (U.ev j).surj x
  have hm : z - U.insert j y ∈ U.project.ker := by
    rw [LinearMap.mem_ker,map_sub,U.project_insert,hx,sub_self]
  rw [U.exact_limit] at hm
  obtain ⟨c,hc⟩ := hm
  exact ⟨(U.ev j).ι c + y,by rw [map_add,U.insert_point,hc,sub_add_cancel]⟩

variable [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k]
    (et : oddEtale X) (free : locallyFreeOne L)

include et free in
theorem insert_injective (j : OddIndex) : Function.Injective (U.insert j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hm : x ∈ (U.ev j).π.ker := by
    rw [LinearMap.mem_ker]
    apply inc_injective D L van et free j
    rw [← U.project_insert,hx,map_zero,map_zero]
  rw [(U.ev j).exact] at hm
  obtain ⟨c,rfl⟩ := hm
  rw [U.insert_point] at hx
  rw [U.point_injective (hx.trans (map_zero _).symm),map_zero]

def atLevel (et : oddEtale X) (free : locallyFreeOne L) (j : OddIndex) :
    U.middle j ≃ₗ[k] U.part j :=
  (LinearEquiv.ofInjective (U.insert j) (U.insert_injective et free j)).trans
    (LinearEquiv.ofEq _ _ (U.range_insert j))

theorem atLevel_val (j : OddIndex) (x : U.middle j) :
    (U.atLevel et free j x).val = U.insert j x := rfl

theorem atLevel_over (j : OddIndex) (x : U.middle j) :
    U.evaluation.π (U.atLevel et free j x).val =
      (identify D L van et free j ((U.ev j).π x)).val :=
  U.project_insert j x

theorem atLevel_point (j : OddIndex) (c : k) :
    (U.atLevel et free j ((U.ev j).ι c)).val = U.evaluation.ι c :=
  U.insert_point j c

end PointedTower
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

