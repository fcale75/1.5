import ACSP.DihedralProductNonzero

/-! # A section of a trivial bundle on a proper integral scheme is detected at one point -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
set_option maxHeartbeats 1800000
namespace SectionDivisor
variable {X : Scheme.{0}} {k : Type} [Field k]
    {z : Spec (CommRingCat.of k) ⟶ X} {U : X.Opens} {K N L : X.Modules}
variable {p : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.IsIntegral X]
    [UniversallyClosed p]

theorem zero_by_frame (rat : z ≫ p = 𝟙 _)
    {e : Γ(L,⊤)} (he : LocalFrameMap.FrameOn L ⊤ e)
    (x : Γ(L,⊤)) (van : (LocalFrameMap.pull z L).app ⊤ x = 0) : x = 0 := by
  obtain ⟨a,ha⟩ := (DeckValue.gen he).2 x
  change a • e = x at ha
  have eq : LocalFrameMap.res L (le_top : (⊤ : X.Opens) ≤ ⊤) x = a • e := by
    change L.presheaf.map (𝟙 _) x = _
    rw [CategoryTheory.Functor.map_id]
    exact ha.symm
  have mem : z (IsLocalRing.closedPoint k) ∈ (⊤ : X.Opens) := trivial
  have h := (value_zero mem he eq).mp van
  obtain ⟨c,hc⟩ := global_constant rat a
  have v : a = scalars p ⊤ c := by
    have t := hc ⊤
    change X.presheaf.map (𝟙 _) a = _ at t
    rw [CategoryTheory.Functor.map_id] at t
    exact t
  have zero : c = 0 := by
    apply (PointImage.scalar_bijective rat mem).1
    change z.app ⊤ (scalars p ⊤ c) = z.app ⊤ (scalars p ⊤ 0)
    rw [← v,h,map_zero,map_zero]
  rw [← ha,v,zero,map_zero,zero_smul]

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
