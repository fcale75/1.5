import ACSP.ChartDiagram
import ACSP.CoverComplexFaces
import ACSP.ChartGenericInjective
import ACSP.FiniteModuloInjective

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {L H : X.Modules} {U V : X.Opens}
    {B : Type} [AddCommGroup B] {Q : PicardSystem X B} {a : B}

variable [AlgebraicGeometry.IsIntegral X] {ι : Type} {W : ι → X.Opens}

namespace LineCover
variable (D : LineCover H L ι) (o : ι)
attribute [local instance] LineCover.ne

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    [Algebra k X.functionField]
    (hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c)

attribute [local instance] patch_ne
open CoverComplex
variable [DecidableEq ι]

def compare : family p D.U L →ₗ[k] (Finset ι → X.functionField) where
  toFun x J := Generic.linear D.frames o (patch D.U J) hk (x J)
  map_add' x y := funext fun J => map_add (Generic.linear D.frames o (patch D.U J) hk) (x J) (y J)
  map_smul' c x := funext fun J => map_smul (Generic.linear D.frames o (patch D.U J) hk) c (x J)

omit [DecidableEq ι] in
theorem compare_injective : Function.Injective (D.compare o hk) := by
  intro x y e
  funext J
  exact Generic.injective_of_cover D.frames o D.cover (U := patch D.U J) (congrFun e J)

theorem compare_diff (x : family p D.U L) :
    D.compare o hk (CoverComplex.diff p D.U L x) = Diagram.diff (k := k) (D.compare o hk x) := by
  funext J
  change Generic.linear D.frames o (patch D.U J) hk (∑ i ∈ J, entry p D.U L x (J.erase i)
    (patch_anti D.U (Finset.erase_subset _ _))) =
      ∑ i ∈ J, D.compare o hk x (J.erase i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Generic.restrict D.frames o (patch_anti D.U (Finset.erase_subset i J)) _

omit [DecidableEq ι] in
theorem compare_faces (n : ℕ) (pos : 0 < n) :
    (faces p D.U L n).map (D.compare o hk) = Diagram.cochains (D.diagram o hk) n := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨fun J => ⟨y J,rfl⟩,fun J h => ?_⟩
    have eq : J.card = n := by
      by_contra a
      apply h
      change Generic.linear D.frames o (patch D.U J) hk (y J) = 0
      rw [hy J a,map_zero]
    exact ⟨Finset.card_pos.mp (eq.symm ▸ pos),eq⟩
  · rintro ⟨h,e⟩
    change ∀ J, ∃ s : Sections p L (patch D.U J), Generic.linear D.frames o (patch D.U J) hk s = x J at h
    choose y hy using h
    refine ⟨y,fun J ne => ?_,funext hy⟩
    apply Generic.injective_of_cover D.frames o D.cover (U := patch D.U J)
    change Generic.linear D.frames o (patch D.U J) hk (y J) = Generic.linear D.frames o (patch D.U J) hk 0
    rw [hy,map_zero]
    exact Classical.byContradiction fun a => ne (e J a).2

end LineCover
end
end ACSP.Polarization.Finiteness
