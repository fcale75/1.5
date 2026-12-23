import ACSP.DihedralTestPoint

/-! # A section over the divisor z = 0 with nonzero value at the test point -/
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

def yOnX : C := G.P.pullClass G.Q (G.V.p y₀).left G.a

theorem y_pull : S.pullClass G.Q G.V.toSquare.left (G.yClass S) = G.yOnX := by
  rw [yClass,← G.P.pull_comp S G.Q,← Over.comp_left,CurvePower.toSquare,prod.lift_snd]
  rfl

include cut ht in
theorem y_nonzero : ∃ v : Γ(S.rep (G.yClass S),⊤),
    (LocalFrameMap.pull G.testPoint.left (S.rep (G.yClass S))).app ⊤ v ≠ 0 := by
  let i := G.P.comparison S (p₂).left G.a
  refine ⟨(alongSection i).app ⊤ s,?_⟩
  intro zero
  have van := (composite_zero i s G.testPoint.left).mp zero
  have e := (over_origin G.V.E (G.testPoint ≫ p₂)).mp ((cut _ _).mp van)
  rw [testPoint,prod.lift_snd] at e
  exact ht e

include cut ht in
theorem product_nonzero :
    ∃ (t : S.rep (G.yClass S) ⟶ (pushforward G.V.toSquare.left).obj (G.Q.rep G.productClass))
      (v : Γ(S.rep (G.yClass S),⊤)),
      (LocalFrameMap.pull G.testInX.left (G.Q.rep G.productClass)).app ⊤ (t.app ⊤ v) ≠ 0 := by
  obtain ⟨v,hv⟩ := G.y_nonzero S cut ht
  let i := ((S.pull_iff G.Q _ _ _).mp (G.y_pull S)).some
  let x : Γ(G.Q.rep G.yOnX,⊤) := (alongSection i).app ⊤ v
  have hx : (LocalFrameMap.pull G.testInX.left (G.Q.rep G.yOnX)).app ⊤ x ≠ 0 := by
    intro z
    have e := (composite_zero i v G.testInX.left).mp z
    rw [← Over.comp_left,G.test_proj] at e
    exact hv e
  obtain ⟨b,hb⟩ := multiply_many G.Q G.extraFactor G.yOnX Finset.univ x hx
    (G.extra_nonzero cut ht)
  exact ⟨alongSection i ≫ (pushforward G.V.toSquare.left).map b,v,hb⟩

end RowData
end
end ACSP.Arithmetic.Dihedral
