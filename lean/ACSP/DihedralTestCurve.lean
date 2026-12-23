import ACSP.DihedralNegativeLine

/-! # Restriction to the curve (x,T,−x,0,…) -/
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

def testCurve : G.V.E ⟶ G.V.X :=
  Fan.IsLimit.lift G.V.prod
    (Sum.elim ![𝟙 G.V.E,toBase G.V.E ≫ G.t,(𝟙 G.V.E)⁻¹] (fun _ => 1))

theorem curve_proj (i : Fin 3 ⊕ Fin m) :
    G.testCurve ≫ G.V.p i =
      Sum.elim ![𝟙 G.V.E,toBase G.V.E ≫ G.t,(𝟙 G.V.E)⁻¹] (fun _ => 1) i :=
  Fan.IsLimit.fac G.V.prod _ i

theorem curve_origin : (1 : pt ⟶ G.V.E) ≫ G.testCurve = G.testInX := by
  have e : (1 : pt ⟶ G.V.E) ≫ toBase G.V.E = 𝟙 pt := by
    ext1
    exact Over.w (1 : pt ⟶ G.V.E)
  apply Fan.IsLimit.hom_ext G.V.prod
  intro i
  change ((1 : pt ⟶ G.V.E) ≫ G.testCurve) ≫ G.V.p i = G.testInX ≫ G.V.p i
  rw [Category.assoc,G.curve_proj,testInX,Category.assoc,G.V.surface_proj]
  rcases i with i|i
  · fin_cases i <;> simp [testPoint,comp_one,GrpObj.comp_inv,← Category.assoc,e]
  exact (comp_one _).trans (comp_one _).symm

theorem curve_class :
    G.Q.pullClass G.P G.testCurve.left R.bundle =
      0 - G.a - G.P.pullClass G.P (inverseMap G.V.E) G.a := by
  have b : R.bundle = geometricLine G.V.p G.P G.Q G.a G.t := G.model.bundle
  have e (f : G.V.X ⟶ G.V.E) (a : G.A) :
      G.Q.pullClass G.P G.testCurve.left (G.P.pullClass G.Q f.left a) =
        G.P.pullClass G.P (G.testCurve ≫ f).left a :=
    (G.P.pull_comp G.Q G.P f.left G.testCurve.left a).symm
  rw [b]
  simp only [geometricLine,crossClass,map_add,map_sub,map_sum,e,comp_mul,G.curve_proj]
  simp [G.P.at_one,G.P.pull_id,inverseMap]
  exact G.P.constant G.P G.t G.a

end RowData
end
end ACSP.Arithmetic.Dihedral
