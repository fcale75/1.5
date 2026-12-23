import ACSP.DihedralRestrictionTest

/-! # A test for surjectivity on the square using two evaluations at the same point -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {D O C : Type} [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} {R : EllipticRows B}
    {d : AbelianInvariants k} [IsAlgClosed k]
namespace RowData
variable (G : RowData R d) {L : Type} [AddCommGroup L]
    (S : PicardSystem (G.V.E ⨯ G.V.E).left L)
open FirstPull PointRestriction CurveSquare
local notation "J" => Fin 3 ⊕ Fin m
local notation "x₀" => (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "z₀" => (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m)
open Scheme.Modules BundleChain SectionDivisor

theorem lift_at_point (law : AbelianLaws d)
    {s : Γ(G.P.rep G.a,⊤)} (cut : CutsOut (L := G.P.rep G.a) s (identityPoint G.V.E))
    (t : S.rep (G.yClass S) ⟶ (pushforward G.V.toSquare.left).obj (G.Q.rep G.productClass))
    (v : Γ(S.rep (G.yClass S),⊤)) (w : pt ⟶ G.V.E ⨯ G.V.E)
    (nz : (LocalFrameMap.pull (w ≫ G.V.surface).left (G.Q.rep G.productClass)).app ⊤
      (t.app ⊤ v) ≠ 0)
    (van : ∀ x, (LocalFrameMap.pull (w ≫ G.V.surface).left (G.Q.rep R.bundle)).app ⊤ x = 0) :
    Function.Surjective (G.ordinaryRestriction S) := by
  have := CurveSquare.integral G.V.E
  have := CurveSquare.proper G.V.E
  obtain ⟨h,inc⟩ := G.V.surface_in_face
  obtain ⟨b,c,fac,split,miss⟩ := restriction_test G.V.X.hom (Over.w w)
    (S.line (G.yClass S)) (congrArg Over.Hom.left G.V.square_retract) inc
    G.faceIso (G.surfaceIso S) t v w.left nz van
  exact G.lift_face S cut G.faceIso law miss b c fac split

end RowData
end
end ACSP.Arithmetic.Dihedral
