import ACSP.DihedralMultiplyMany

/-! # The sections from the translated divisors are nonzero at (0,T,0,…) -/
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

def testPoint : pt ⟶ G.V.E ⨯ G.V.E := prod.lift 1 G.t

def testInX : pt ⟶ G.V.X := G.testPoint ≫ G.V.surface

theorem test_proj : G.testInX ≫ G.V.toSquare = G.testPoint := by
  rw [testInX,Category.assoc,G.V.square_retract,Category.comp_id]

theorem test_extra (i : Fin m) : G.testInX ≫ G.V.p (.inr i) = 1 := by
  rw [testInX,Category.assoc,G.V.surface_proj]
  exact comp_one _

def extraFactor (i : Fin m) : C :=
  G.P.pullClass G.Q (G.V.p (.inr i)).left
    (G.P.pullClass G.P (rightTranslate G.t).left G.a)

include cut ht in
theorem extra_nonzero (i : Fin m) : ∃ v : Γ(G.Q.rep (G.extraFactor i),⊤),
    (LocalFrameMap.pull G.testInX.left (G.Q.rep (G.extraFactor i))).app ⊤ v ≠ 0 := by
  let f := G.V.p (.inr i) ≫ rightTranslate G.t
  have eq : G.P.pullClass G.Q f.left G.a = G.extraFactor i :=
    G.P.pull_comp G.P G.Q _ _ _
  let a := ((G.P.pull_iff G.Q _ _ _).mp eq).some
  refine ⟨(alongSection a).app ⊤ s,?_⟩
  intro zero
  have van := (composite_zero a s G.testInX.left).mp zero
  have e := (over_origin G.V.E (G.testInX ≫ f)).mp ((cut _ _).mp van)
  rw [show f = G.V.p (.inr i) ≫ rightTranslate G.t from rfl,← Category.assoc,G.test_extra,translate_point,_root_.one_mul] at e
  exact ht e

end RowData
end
end ACSP.Arithmetic.Dihedral
