import ACSP.LineClassesSmall

/-! # Dividing a frame by a frame. A quotient bundle suffices to form products. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineAtlas

theorem frame_of_product (S : TensorPairing M N L) {x : Γ(M,U)} {y : Γ(N,U)}
    (hy : LocalFrameMap.FrameOn N U y) (h : LocalFrameMap.FrameOn L U (S.mul U x y)) : LocalFrameMap.FrameOn M U x := by
  intro V j
  have b := h V j
  rw [← S.natural] at b
  have d := S.frame _ (PointFrames.frame_restrict hy j)
  apply (d.of_comp_iff' _).mp
  have e : (fun z => S.mul V z (LocalFrameMap.res N j y)) ∘
      (fun r : Γ(X,V) => r • LocalFrameMap.res M j x) =
      (fun r : Γ(X,V) => r • S.mul V (LocalFrameMap.res M j x) (LocalFrameMap.res N j y)) := by
    funext r
    simp only [Function.comp_apply,map_smul,LinearMap.smul_apply]
  rw [e]
  exact b

theorem divide (S : TensorPairing M N L) (B : LineAtlas N W) (C : LineAtlas L W) :
    ∃ A : LineAtlas M W, Multiply A B C := by
  choose e he using fun i => (S.frame (B.e i) (B.basis i)).surjective (C.e i)
  change ∀ i, S.mul (W i) (e i) (B.e i) = C.e i at he
  let A : LineAtlas M W := ⟨e,fun i => frame_of_product S (B.basis i)
    ((he i).symm ▸ C.basis i)⟩
  have d : A.product B S = C := by
    have eq : (A.product B S).e = C.e := funext he
    generalize A.product B S = P at *
    cases P
    cases C
    cases eq
    rfl
  exact ⟨A,d ▸ A.product_ratio B S⟩

theorem multiply_of_quotients {P Q : X.Modules} (l : locallyFreeOne M) (m : locallyFreeOne N)
    (S : TensorPairing P N (functions X)) (R : TensorPairing Q P M) :
    Nonempty (TensorPairing M N Q) := by
  obtain ⟨W,cov,⟨A⟩,⟨B⟩⟩ := common l m
  obtain ⟨D,h⟩ := divide S B (trivial W)
  obtain ⟨E,t⟩ := divide R D A
  refine ⟨A.pairing B E cov ?_⟩
  intro i j U a b
  rw [t a b,mul_assoc,← h a b,trivial_ratio,mul_one]

end LineAtlas
end
end ACSP.Inversion.ProjectivePair.Cech
