import ACSP.OddCohomologyLimit
import ACSP.EvaluationClass

/-! # The evaluation sequence at the origin in the limit over odd integers -/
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


/-- The intended middle term at j is H¹(X, I₀ ⊗ [j]*L). -/
structure PointedTower where
  middle : OddIndex → Type
  [group : ∀ j, AddCommGroup (middle j)]
  [module : ∀ j, Module k (middle j)]
  ev : ∀ j, Evaluation k (middle j) (H D L j)
  changeLevel : ∀ i j, i ≤ j → middle i →ₗ[k] middle j
  law : DirectedSystem middle (fun i j h => ⇑(changeLevel i j h))
  rigid : ∀ i j h c, changeLevel i j h ((ev i).ι c) = (ev j).ι c
  forget : ∀ i j h x, (ev j).π (changeLevel i j h x) = step D L van i j h ((ev i).π x)

attribute [instance] PointedTower.group PointedTower.module
namespace PointedTower
variable {D L van} (U : PointedTower D L van)

attribute [instance] law

abbrev Total := Module.DirectLimit U.middle U.changeLevel

instance totalGroup : AddCommGroup U.Total :=
  Module.DirectLimit.addCommGroup U.middle U.changeLevel

def insert (j : OddIndex) : U.middle j →ₗ[k] U.Total :=
  Module.DirectLimit.of k OddIndex U.middle U.changeLevel j

theorem insert_change {i j : OddIndex} (h : i ≤ j) (x : U.middle i) :
    U.insert j (U.changeLevel i j h x) = U.insert i x :=
  Module.DirectLimit.of_f

def point : k →ₗ[k] U.Total := (U.insert 1).comp (U.ev 1).ι

theorem insert_point (j : OddIndex) (c : k) :
    U.insert j ((U.ev j).ι c) = U.point c := by
  have h : (1 : OddIndex) ≤ j := ⟨j,(_root_.mul_one j).symm⟩
  rw [← U.rigid 1 j h,U.insert_change]
  rfl

def project : U.Total →ₗ[k] Limit D L van :=
  Module.DirectLimit.lift k OddIndex U.middle U.changeLevel
    (fun j => (inc D L van j).comp (U.ev j).π) (by
      intro i j h x
      simp only [LinearMap.comp_apply,U.forget,inc_step])

theorem project_insert (j : OddIndex) (x : U.middle j) :
    U.project (U.insert j x) = inc D L van j ((U.ev j).π x) := by
  unfold project insert
  rw [Module.DirectLimit.lift_of]
  rfl

theorem point_injective : Function.Injective U.point := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨i,h,hi⟩ := Module.DirectLimit.of.zero_exact (f := U.changeLevel) (i := 1)
    (x := (U.ev 1).ι c) hc
  rw [U.rigid] at hi
  exact (U.ev i).inj (hi.trans (map_zero _).symm)

theorem project_surjective : Function.Surjective U.project := by
  intro z
  obtain ⟨j,x,rfl⟩ := Module.DirectLimit.exists_of z
  obtain ⟨y,rfl⟩ := (U.ev j).surj x
  exact ⟨_,U.project_insert j y⟩

theorem exact_limit : U.project.ker = U.point.range := by
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · obtain ⟨i,x,rfl⟩ := Module.DirectLimit.exists_of z
    change U.project (U.insert i x) = 0 → _
    rw [U.project_insert]
    intro hz
    obtain ⟨j,h,hj⟩ := Module.DirectLimit.of.zero_exact (f := step D L van) (i := i)
      (x := (U.ev i).π x) hz
    have hm : U.changeLevel i j h x ∈ (U.ev j).π.ker := by
      rw [LinearMap.mem_ker,U.forget,hj]
    rw [(U.ev j).exact] at hm
    obtain ⟨c,hc⟩ := hm
    refine ⟨c,?_⟩
    rw [← U.insert_point j,hc,U.insert_change]
    rfl
  · rintro ⟨c,rfl⟩
    rw [← U.insert_point 1,U.project_insert,(U.ev 1).kill,map_zero]

def evaluation : Evaluation k U.Total (Limit D L van) where
  «ι» := U.point
  «π» := U.project
  inj := U.point_injective
  surj := U.project_surjective
  exact := U.exact_limit

end PointedTower
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

