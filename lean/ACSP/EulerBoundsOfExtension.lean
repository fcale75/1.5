import ACSP.EulerSectionPull

namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
open Module PicardSystem
noncomputable section
set_option maxHeartbeats 3000000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B) (f : X ⟶ Y)

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
    [IsFinite f.left] [Etale f.left] [Surjective f.left] [AlgebraicGeometry.IsIntegral X.left]

theorem bounds_of_extension (cx : lineFinite X) (cy : lineFinite Y)
    (D : Translations f.left G) (a : B) {U : Y.left.Opens} (cut : cuts Q a U)
    (ne : (f.left ⁻¹ᵁ U : Set X.left).Nonempty) (b : G → Γ(X.left,f.left ⁻¹ᵁ U))
    (det : (Matrix.of fun g i => deckRing (D.over g) U (b i)).det ≠ 0)
    (r : ℕ) {e : Γ(Q.rep (r • a),U)} (he : FrameOn (Q.rep (r • a)) U e)
    (ext : ∀ i, ∃ z : Γ((Scheme.Modules.pullback f.left).obj (Q.rep (r • a)),⊤),
      LocalFrameMap.res _ le_top z = b i • pullSection f.left _ U e) :
    sectionBounds P Q (Q.pullClass P f.left a) a (Fintype.card G) := by
  have both (n : ℕ) :
      Fintype.card G * sections Q (n • a) ≤ sections P ((n+r) • Q.pullClass P f.left a) ∧
      sections P (n • Q.pullClass P f.left a) ≤ Fintype.card G * sections Q ((n+r) • a) := by
    obtain ⟨u,hu⟩ := frame_power Q a cut n
    have := finite_sections Q cy (n • a)
    have := finite_sections Q cy (r • a + n • a)
    have := finite_direct P Q f cx (r • a + n • a)
    have h := product_bounds Y.hom D (Q.line (n • a)) (Q.line (r • a + n • a)) hu ne
      b det (Q.product _ _) (Q.line (r • a)) he ext
    rw [(pull_equiv P Q f _).finrank_eq,(pull_equiv P Q f (n • a)).finrank_eq,
      ← add_smul,add_comm r n,map_nsmul,map_nsmul] at h
    exact h
  exact ⟨r,r,fun n => (both n).1,fun n => (both n).2⟩

end
end ACSP.Polarization.Euler
