import ACSP.DihedralFiberValue

/-! # Multiplication of two sections nonzero at the same point -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
set_option maxHeartbeats 1800000
namespace SectionDivisor
variable {X : Scheme.{0}} {k : Type} [Field k]
    {z : Spec (CommRingCat.of k) ⟶ X} {U : X.Opens} {K N L : X.Modules}

theorem times_nonzero (T : TensorPairing K N L)
    (l : locallyFreeOne K) (n : locallyFreeOne N)
    {x : Γ(K,⊤)} {s : Γ(N,⊤)}
    (hx : (LocalFrameMap.pull z K).app ⊤ x ≠ 0)
    (hs : (LocalFrameMap.pull z N).app ⊤ s ≠ 0) :
    (LocalFrameMap.pull z L).app ⊤ ((times T s).app ⊤ x) ≠ 0 := by
  obtain ⟨V,hv,e,he⟩ := l (z (IsLocalRing.closedPoint k))
  obtain ⟨W,le,⟨_,u,hu⟩,mem⟩ := affine_frame n V _ hv
  have h := PointFrames.frame_restrict he le
  obtain ⟨a,ha⟩ := (DeckValue.gen hu).2 (LocalFrameMap.res N le_top s)
  obtain ⟨b,hb⟩ := (DeckValue.gen h).2 (LocalFrameMap.res K le_top x)
  have na := mt (value_zero mem hu (a := a) ha.symm).mpr hs
  have nb := mt (value_zero mem h (a := b) hb.symm).mpr hx
  have eq := (LocalFrameMap.naturality (times T s) (le_top : W ≤ ⊤) x).symm
  change b • _ = _ at hb
  rw [← hb,times_formula T (a := a) (u := u) ha.symm] at eq
  apply mt (value_zero mem (PointFrames.product_frame T h hu) eq).mp
  have : Nonempty (z ⁻¹ᵁ W : (Spec (CommRingCat.of k)).Opens) :=
    ⟨⟨IsLocalRing.closedPoint k,mem⟩⟩
  rw [map_mul]
  exact mul_ne_zero nb na

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
