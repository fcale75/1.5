import ACSP.DihedralLiftPoint

/-! # Evaluating a section using a local frame near a rational point -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
set_option maxHeartbeats 1800000
namespace SectionDivisor
variable {X : Scheme.{0}} {k : Type} [Field k]
    {z : Spec (CommRingCat.of k) ⟶ X} {U : X.Opens} {K N L : X.Modules}

theorem value_zero (mem : z (IsLocalRing.closedPoint k) ∈ U)
    {e : Γ(L,U)} (he : LocalFrameMap.FrameOn L U e)
    {x : Γ(L,⊤)} {a : Γ(X,U)}
    (eq : LocalFrameMap.res L le_top x = a • e) :
    (LocalFrameMap.pull z L).app ⊤ x = 0 ↔ z.app U a = 0 := by
  have val := LocalFrameMap.naturality (LocalFrameMap.pull z L) (le_top : U ≤ ⊤) x
  rw [eq] at val
  let M := (pullback z).obj L
  let y : Γ(M,⊤) := (LocalFrameMap.pull z L).app ⊤ x
  have v : z.app U a • LocalFrameMap.pullSection z L U e =
      LocalFrameMap.res M le_top y := (LocalFrameMap.pull_smul z a e).symm.trans val
  have restr (V : (Spec (CommRingCat.of k)).Opens) (h : V = ⊤) :
      LocalFrameMap.res M (le_top : V ≤ ⊤) y = 0 ↔ y = 0 := by
    subst V
    change M.presheaf.map (𝟙 _) y = 0 ↔ y = 0
    rw [CategoryTheory.Functor.map_id]
    rfl
  have r := restr _ (PointImage.preimage_top mem)
  change y = 0 ↔ _
  rw [← r,← v]
  constructor
  · intro h
    apply (PointImage.pulled_basis he).1
    exact h.trans (zero_smul _ _).symm
  intro h
  rw [h,zero_smul]

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
