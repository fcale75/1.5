import ACSP.LineFrameGerms

/-! # Comparing sections written in coordinates with sections of the line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)
variable [AddCommGroup P] {R : LocalFunctions k P} {F : LocalFunctions.Frame k P}

theorem represented (g : Germs r R) (c : B.Compatible F) (f : R.sections F) :
    B.Represented f.val := by
  intro x
  obtain ⟨W,hx,t,_,ht⟩ := c x
  obtain ⟨A,ha,a,h⟩ := (g x _).mp (f.property x)
  let j : A ⊓ W ≤ A := inf_le_left
  let l : A ⊓ W ≤ W := inf_le_right
  refine ⟨A ⊓ W,⟨ha,hx⟩,X.presheaf.map (homOfLE j).op a • restrict p L l t,?_⟩
  intro y hy
  rw [B.ev_mul,B.ev_res,restrict_value,h]
  rw [mul_comm _ (f.val y),mul_assoc,ht,mul_one]

theorem section_mem (g : Germs r R) (c : B.Compatible F) (z : Sections p L ⊤) :
    (fun x => B.ev x (U := ⊤) trivial z) ∈ R.sections F := by
  intro x
  obtain ⟨W,hx,t,frame,ht⟩ := c x
  obtain ⟨a,ha⟩ := (frame W le_rfl).2 (restrict p L (show W ≤ ⊤ from le_top) z)
  change a • restrict p L (le_refl W) t = restrict p L (show W ≤ ⊤ from le_top) z at ha
  refine (g x _).mpr ⟨W,hx,a,fun y hy => ?_⟩
  change value (r y) hy a = (F x y).val * B.ev y (U := ⊤) trivial z
  rw [← B.ev_res y (show W ≤ ⊤ from le_top) hy,← ha,B.ev_mul,B.ev_res,
    mul_left_comm,ht,mul_one]

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
