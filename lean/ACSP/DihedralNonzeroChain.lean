import ACSP.DihedralTwoRestrictions
import ACSP.PointImageNormalize

/-! # One nonzero global value suffices to split the restriction -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
set_option maxHeartbeats 1800000
namespace SectionDivisor
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {j : Z ⟶ X} {g : X ⟶ Y}
    {h : Y ⟶ Z} {L P : X.Modules} {N : Z.Modules} {M : Y.Modules}
variable {k : Type} [Field k] {q : Y ⟶ Spec (CommRingCat.of k)}
    {e : Spec (CommRingCat.of k) ⟶ Y} [AlgebraicGeometry.IsIntegral Y]
    [UniversallyClosed q]

theorem nonzero_chain (rat : e ≫ q = 𝟙 _) (line : locallyFreeOne M)
    (ret : f ≫ g = 𝟙 Y)
    (c : M ⟶ (pushforward g).obj P) (b : P ⟶ (pushforward f).obj M)
    (s : Γ(M,⊤)) (nz : b.app ⊤ (c.app ⊤ s) ≠ 0) :
    IsIso (chain ret c b) := by
  let a := chain ret c b
  let i := pushforwardId Y
  have h : a.app ⊤ s ≠ 0 := by
    have eq : a.app ⊤ s = (show Γ(M,⊤) from b.app ⊤ (c.app ⊤ s)) :=
      combined_global g ret M _
    exact fun h => nz (eq.symm.trans h)
  obtain ⟨u,hu⟩ := constant_endomorphism rat line (a ≫ i.hom.app M)
  have eq : a = scalarMap q M u ≫ i.inv.app M := by
    rw [← hu,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
  have ne : u ≠ 0 := by
    intro zero
    apply h
    rw [eq,zero,PointImage.scalar_zero,CategoryTheory.Limits.zero_comp]
    rfl
  change IsIso a
  rw [eq]
  change IsIso ((PointImage.scalarIso q M (Units.mk0 u ne)).hom ≫ i.inv.app M)
  infer_instance

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
