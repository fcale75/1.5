import ACSP.DihedralTestCurve
import ACSP.DihedralOriginPair

/-! # Surjectivity of ordinary restriction from the full power to the square -/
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
local notation "p₂" => (prod.snd : G.V.E ⨯ G.V.E ⟶ G.V.E)
variable {s : Γ(G.P.rep G.a,⊤)} (cut : CutsOut (L := G.P.rep G.a) s (identityPoint G.V.E))
    (ht : G.t ≠ 1)

include cut in
theorem test_vanishing (law : AbelianLaws d) (x : Γ(G.Q.rep R.bundle,⊤)) :
    (LocalFrameMap.pull G.testInX.left (G.Q.rep R.bundle)).app ⊤ x = 0 := by
  let i := ((G.Q.pull_iff G.P _ _ _).mp G.curve_class).some
  have zero := negative_line G.P cut (origin_not_dominant law G.one)
    ((alongSection i).app ⊤ x)
  rw [← G.curve_origin,Over.comp_left]
  apply (composite_zero i x (identityPoint G.V.E)).mp
  change (LocalFrameMap.pull (identityPoint G.V.E) _).app ⊤
    (show Γ(G.P.rep (0 - G.a - G.P.pullClass G.P (inverseMap G.V.E) G.a),⊤)
      from (alongSection i).app ⊤ x) = 0
  rw [zero,map_zero]

include cut ht in
theorem restriction_surjective (law : AbelianLaws d) :
    Function.Surjective (G.ordinaryRestriction S) := by
  obtain ⟨t,v,nz⟩ := G.product_nonzero S cut ht
  exact G.lift_at_point S law cut t v G.testPoint nz (G.test_vanishing cut law)

end RowData
end
end ACSP.Arithmetic.Dihedral
