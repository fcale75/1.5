import ACSP.LineFrameExpansion

/-! # Change of coordinates from a family of local sections -/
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

variable [AddCommGroup P] {R : LocalFunctions k P}

theorem same_of_local (g : Germs r R) (F : LocalFunctions.Frame k P) (c : P → kˣ)
    (localize : ∀ x, ∃ W : X.Opens, origin (r x) ∈ W ∧ ∃ t : Γ(L,W),
      ∀ y (hy : origin (r y) ∈ W), (F x y).val * B.ev y hy t = (c y).val) :
    R.Same F B.coordinates := by
  refine ⟨c,fun x => ?_⟩
  obtain ⟨A,hx,t,ht⟩ := localize x
  obtain ⟨W,hw,s,hs,he⟩ := B.compatible_coordinates x
  let i : A ⊓ W ≤ A := inf_le_left
  let j : A ⊓ W ≤ W := inf_le_right
  obtain ⟨a,ha⟩ := (hs _ j).2 (LocalFrameMap.res L i t)
  refine (g x _).mpr ⟨A ⊓ W,⟨hx,hw⟩,a,fun y hy => ?_⟩
  have e : B.ev y (i hy) t = value (r y) hy a * B.ev y (j hy) s := by
    rw [← B.ev_restrict y i hy,← ha,B.ev_mul,B.ev_restrict]
  apply mul_right_cancel₀ (F x y).ne_zero
  rw [← Units.val_mul,div_mul_cancel,Units.val_mul,← ht y (i hy),e]
  calc
    _ = value (r y) hy a * (F x y).val * ((B.coordinates x y).val * B.ev y (j hy) s) := by
      rw [he,mul_one]
    _ = _ := by ac_rfl

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
