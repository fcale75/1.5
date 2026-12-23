import ACSP.SimpleZeroIdeal

/-! # The frame conditions give the scheme-theoretic divisor of a section -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap RationalValue
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {k G : Type} [Field k] [Zero G] {X Y : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : G → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules} {f : Y ⟶ X}

namespace PointFrames
variable (D : PointFrames p r L) {s : Sections p L ⊤}

theorem cuts_out [JacobsonSpace X] (zero : D.ZeroLocus s) (simple : D.DividesAtZero s) :
    SectionDivisor.CutsOut (L := L) s (r 0) := by
  intro Z t
  constructor
  · intro h
    let g := (t ≫ p) ≫ r 0
    have over : g ≫ p = t ≫ p := by unfold g; rw [Category.assoc,D.rat,Category.comp_id]
    have kill : (pull g L).app ⊤ s = 0 := D.through_origin zero _
    obtain ⟨W,_,⟨aff,e,fr⟩,mem⟩ := affine_frame D.free ⊤ (origin (r 0)) trivial
    refine ⟨t ≫ p,affine_equal aff (D.image_at_zero zero kill mem)
      (D.image_at_zero zero h mem) ?_⟩
    ext a
    let b := value (r 0) mem a
    have van : value (r 0) mem (a - scalars p W b) = 0 := by
      rw [map_sub,RationalValue.constant _ (D.rat 0),sub_eq_zero]
    have left := D.kills_ideal zero simple kill mem fr van
    have right := D.kills_ideal zero simple h mem fr van
    rw [map_sub,sub_eq_zero,scalar_app,over] at left
    rw [map_sub,sub_eq_zero,scalar_app] at right
    exact left.trans right.symm
  rintro ⟨g,rfl⟩
  exact D.through_origin zero g

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
