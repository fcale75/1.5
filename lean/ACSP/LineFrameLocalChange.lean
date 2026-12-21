import ACSP.LineFramePicardSum

/-! # A regular change of coordinates acts on local sections near any given point -/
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
variable (A : PointFrames p r M) [AddCommGroup P] {R : LocalFunctions k P}
    {c : P → kˣ} (g : Germs r R)
    (hc : R.RegularChange A.coordinates B.coordinates c)

include g hc in
theorem local_change (s : Γ(M,U)) (x : P) (hx : origin (r x) ∈ U) :
    ∃ W : X.Opens, W ≤ U ∧ origin (r x) ∈ W ∧ ∃ t : Γ(L,W),
      ∀ y (hy : origin (r y) ∈ W) (m : origin (r y) ∈ U),
        B.ev y hy t = (c y).val * A.ev y m s := by
  obtain ⟨D,hd,d,h⟩ := (g x _).mp (hc x)
  obtain ⟨E,he,u,hu,eu⟩ := A.compatible_coordinates x
  obtain ⟨F,hf,v,_,ev⟩ := B.compatible_coordinates x
  let W := (U ⊓ D) ⊓ (E ⊓ F)
  let i : W ≤ U := inf_le_left.trans inf_le_left
  let j : W ≤ D := inf_le_left.trans inf_le_right
  let l : W ≤ E := inf_le_right.trans inf_le_left
  let n : W ≤ F := inf_le_right.trans inf_le_right
  obtain ⟨a,ha⟩ := (hu _ l).2 (LocalFrameMap.res M i s)
  refine ⟨W,i,⟨⟨hx,hd⟩,he,hf⟩,X.presheaf.map (homOfLE j).op d •
    a • LocalFrameMap.res L n v,fun y hy m => ?_⟩
  rw [B.ev_mul,B.ev_mul,B.ev_restrict,restrict_value,h,← A.ev_restrict y i hy,← ha,
    A.ev_mul,A.ev_restrict]
  let w := B.coordinates x y * c y / A.coordinates x y
  have eq : w.val * (A.coordinates x y).val =
      (B.coordinates x y).val * (c y).val := by
    rw [← Units.val_mul,← Units.val_mul,div_mul_cancel]
  calc
    _ = (w.val * (A.coordinates x y).val) *
        (value (r y) hy a * B.ev y (n hy) v * A.ev y (l hy) u) := by
      conv_rhs =>
        rw [show ∀ a b d e : k, a*b*(d*e) = a*d*(b*e) from fun _ _ _ _ => by ac_rfl, eu, mul_one]
    _ = _ := by
      rw [eq,show ∀ a b d e f : k, a*b*(d*e*f) = (a*e)*(b*(d*f)) from
        fun _ _ _ _ _ => by ac_rfl,ev,one_mul]

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
