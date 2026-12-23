import ACSP.ChartGenericLine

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

def frames : LineAtlas L D.U := ⟨D.e,D.frame⟩

def sections : LineAtlas H D.U :=
  ⟨fun i => LocalFrameMap.res _ le_top (D.s i),fun i => cut_frame (D.cut i)⟩

def u (i : ι) : X.functionField :=
  Generic.read D.sections o (D.U i) (D.sections.e i)

theorem u_ne (i : ι) : D.u o i ≠ 0 :=
  Generic.nonzero D.sections o (D.sections.basis i)

def ratio (i j : ι) : Γ(X,D.U i) :=
  D.sections.coord (i := i) le_rfl (LocalFrameMap.res H le_top (D.s j))

omit [AlgebraicGeometry.IsIntegral X] in
theorem ratio_eq (i j : ι) :
    LocalFrameMap.res H (show D.U i ≤ ⊤ from le_top) (D.s j) =
      D.ratio i j • D.sections.e i := by
  have h := D.sections.expansion (i := i) (le_refl (D.U i)) (LocalFrameMap.res H le_top (D.s j))
  unfold LineAtlas.vector at h
  rw [Euler.same_open] at h
  exact h.symm

omit [AlgebraicGeometry.IsIntegral X] in
theorem basic (i j : ι) : X.basicOpen (D.ratio i j) = D.U i ⊓ D.U j :=
  Euler.basic_of_cut (D.cut j) (D.sections.basis i) (D.ratio_eq i j)

theorem read_section (i j : ι) :
    Generic.read D.sections o (D.U i) (LocalFrameMap.res H le_top (D.s j)) = D.u o j := by
  have : Nonempty (D.U i ⊓ D.U j : X.Opens) := inf_ne (D.U i) (D.U j)
  let a : D.U i ⊓ D.U j ≤ D.U i := inf_le_left
  let b : D.U i ⊓ D.U j ≤ D.U j := inf_le_right
  change _ = Generic.read D.sections o (D.U j) (LocalFrameMap.res H le_top (D.s j))
  rw [← Generic.restrict D.sections o a,← Generic.restrict D.sections o b,
    LineAtlas.restrict_twice,LineAtlas.restrict_twice]

theorem ratio_germ (i j : ι) :
    X.germToFunctionField (D.U i) (D.ratio i j) = D.u o j / D.u o i := by
  have h := D.read_section o i j
  rw [D.ratio_eq,Generic.smul] at h
  exact (eq_div_iff (D.u_ne o i)).mpr h

end LineCover
end
end ACSP.Polarization.Finiteness
