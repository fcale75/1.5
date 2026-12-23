import ACSP.EulerDeckBounds
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}

variable {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) {f : Y ⟶ X}
variable {G : Type} [Group G] [Fintype G]
open Module
variable [DecidableEq G] [IsFinite f] [Etale f] [Surjective f] [AlgebraicGeometry.IsIntegral Y]
    (D : Translations f G) (n : locallyFreeOne N) (l : locallyFreeOne L)
    {u : Γ(N,U)} (hu : FrameOn N U u)
    (ne : (f ⁻¹ᵁ U : Set Y).Nonempty) (b : G → Γ(Y,f ⁻¹ᵁ U))
    (det : (Matrix.of fun g i => deckRing (D.over g) U (b i)).det ≠ 0)
    [Module.Finite k (Sections p N ⊤)] [Module.Finite k (Sections p L ⊤)]
    [Module.Finite k (Sections p (directImage L f) ⊤)]

include ne det n l hu in
theorem product_bounds (S : TensorPairing M N L) (m : locallyFreeOne M)
    {e : Γ(M,U)} (he : FrameOn M U e)
    (ext : ∀ i, ∃ z : Γ((Scheme.Modules.pullback f).obj M,⊤),
      LocalFrameMap.res _ le_top z = b i • pullSection f M U e) :
    Fintype.card G * finrank k (Sections p N ⊤) ≤ finrank k (Sections p (directImage L f) ⊤) ∧
    finrank k (Sections p (directImage N f) ⊤) ≤ Fintype.card G * finrank k (Sections p L ⊤) := by
  obtain ⟨T,eq⟩ := pull_product f S m n he hu
  choose z hz using ext
  exact deck_bounds p D n l hu (PointFrames.product_frame S he hu) ne b det
    (fun i => productMap p T (z i))
    (fun i t => product_coord T eq (pull_generator f hu)
      (pull_generator f (PointFrames.product_frame S he hu)) (hz i) t)

end
end ACSP.Polarization.Euler
