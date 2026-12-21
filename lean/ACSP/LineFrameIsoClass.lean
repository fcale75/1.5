import ACSP.LineFrameClasses

/-! # Isomorphic line bundles have equivalent coordinate descriptions -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)

variable (A : PointFrames p r M) (e : M ≅ L)

def isoScalar (x : P) : kˣ :=
  Units.mk0 (B.ev x (A.frame x).mem (e.hom.app _ (A.frame x).t))
    ((B.ev_ne x (A.frame x).mem _).mpr
      ⟨_,le_rfl,(A.frame x).mem,frame_iso e (A.frame x).frame⟩)

theorem ev_iso (x : P) (hx : origin (r x) ∈ U) (s : Γ(M,U)) :
    B.ev x hx (e.hom.app U s) = A.ev x hx s * (B.isoScalar A e x).val := by
  let W := U ⊓ (A.frame x).dom
  let i : W ≤ U := inf_le_left
  let j : W ≤ (A.frame x).dom := inf_le_right
  have h : origin (r x) ∈ W := ⟨hx,(A.frame x).mem⟩
  obtain ⟨a,ha,eq⟩ := A.expansion x h i j s
  rw [← B.ev_restrict x i h,← naturality,ha,e.hom.app_smul,naturality,B.ev_mul,
    B.ev_restrict,eq]
  rfl

include e in
theorem same_iso [AddCommGroup P] {R : LocalFunctions k P} (g : Germs r R) :
    R.Same A.coordinates B.coordinates := by
  apply B.same_of_local g A.coordinates (B.isoScalar A e)
  intro x
  obtain ⟨W,hx,t,_,h⟩ := A.compatible_coordinates x
  exact ⟨W,hx,e.hom.app W t,fun y hy => by rw [B.ev_iso A e,← mul_assoc,h,one_mul]⟩

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
