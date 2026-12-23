import ACSP.DihedralFaceIndex

/-! # The Poincaré factor disappears on z = 0 -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
namespace CurvePower
open CurveSquare
variable {O : Type} [Ring O] {m : ℕ} (V : CurvePower k O (Fin 3 ⊕ Fin m))
local notation "J" => Fin 3 ⊕ Fin m
local notation "x₀" => (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "z₀" => (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m)
open SectionDivisor FirstPull

def eraseZ : V.X ⟶ V.X :=
  Fan.IsLimit.lift V.prod (fun i => if i = z₀ then 1 else V.p i)

theorem erase_proj (i : Fin 3 ⊕ Fin m) :
    V.eraseZ ≫ V.p i = if i = z₀ then 1 else V.p i :=
  Fan.IsLimit.fac V.prod _ i

theorem erase_face : V.faceMap ≫ V.eraseZ.left = V.faceMap := by
  suffices e : V.faceOver ≫ V.eraseZ = V.faceOver from congrArg Over.Hom.left e
  apply Fan.IsLimit.hom_ext V.prod
  intro i
  change (V.faceOver ≫ V.eraseZ) ≫ V.p i = V.faceOver ≫ V.p i
  rw [Category.assoc,V.erase_proj]
  split
  · subst i
    rw [comp_one,V.face_zero]
  rfl

end CurvePower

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

def extraClass : C :=
  ∑ j : Fin m, G.P.pullClass G.Q (G.V.p (.inr j)).left
    (G.P.pullClass G.P (rightTranslate G.t).left G.a)

def productClass : C := G.P.pullClass G.Q (G.V.p y₀).left G.a + G.extraClass

theorem erase_class :
    G.Q.pullClass G.Q G.V.eraseZ.left R.bundle =
      G.Q.pullClass G.Q G.V.eraseZ.left G.productClass := by
  have b : R.bundle = geometricLine G.V.p G.P G.Q G.a G.t := G.model.bundle
  have e (f : G.V.X ⟶ G.V.E) (a : G.A) :
      G.Q.pullClass G.Q G.V.eraseZ.left (G.P.pullClass G.Q f.left a) =
        G.P.pullClass G.Q (G.V.eraseZ ≫ f).left a :=
    (G.P.pull_comp G.Q G.Q f.left G.V.eraseZ.left a).symm
  rw [b,geometricLine,productClass,extraClass,map_add,map_add,map_add]
  suffices z : G.Q.pullClass G.Q G.V.eraseZ.left
      (crossClass G.V.p G.P G.Q G.a x₀ z₀) = 0 by rw [z,zero_add]
  simp only [crossClass,map_sub,e,comp_mul,G.V.erase_proj]
  simp [G.P.at_one]

def faceIso :
    (Scheme.Modules.pullback G.V.faceMap).obj (G.Q.rep R.bundle) ≅
    (Scheme.Modules.pullback G.V.faceMap).obj (G.Q.rep G.productClass) :=
  let i := G.Q.comparison G.Q G.V.eraseZ.left R.bundle
  let j := G.Q.comparison G.Q G.V.eraseZ.left G.productClass
  let u := i ≪≫ eqToIso (congrArg G.Q.rep G.erase_class) ≪≫ j.symm
  (compositePull _ G.V.erase_face).symm ≪≫
    (Scheme.Modules.pullback G.V.faceMap).mapIso u ≪≫ compositePull _ G.V.erase_face

end RowData
end
end ACSP.Arithmetic.Dihedral
