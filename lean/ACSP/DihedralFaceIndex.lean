import ACSP.DihedralZeroCoordinate
import ACSP.DihedralTwistedRestriction

/-! # Applying the index theorem along z = 0 -/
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

def zClass : C := G.P.pullClass G.Q (G.V.p z₀).left G.a

def twist : C := subtractZ G.V.p G.P G.Q G.a G.t

def twistPair : TensorPairing (G.Q.rep G.twist) (G.Q.rep G.zClass) (G.Q.rep R.bundle) :=
  (G.Q.product G.twist G.zClass).transport (Iso.refl _) (Iso.refl _)
    (eqToIso (congrArg G.Q.rep (show G.twist + G.zClass = R.bundle by
      rw [twist,subtractZ,zClass,sub_add_cancel]
      exact G.model.bundle.symm)))

variable {s : Γ(G.P.rep G.a,⊤)}
    (cut : CutsOut (L := G.P.rep G.a) s (identityPoint G.V.E))
    {M : G.V.face.Modules}
    (i : (Scheme.Modules.pullback G.V.faceMap).obj (G.Q.rep R.bundle) ≅ M)

def faceKernel (law : AbelianLaws d) (cut : CutsOut (L := G.P.rep G.a) s
    (identityPoint G.V.E)) :
    G.Q.rep G.twist ≅ kernel (alongSection i) :=
  twistedKernel G.twistPair
    (G.V.face_cut (G.P.comparison G.Q (G.V.p z₀).left G.a) cut)
    i (G.Q.line G.zClass) (G.V.face_not_dominant law G.one) (G.Q.line G.twist)

include cut in
theorem lift_face (law : AbelianLaws d)
    (miss : ¬ Function.Surjective (onSections G.V.X.hom (alongSection i) ⊤))
    (b : (pushforward G.V.faceMap).obj M ⟶ (pushforward G.V.surface.left).obj
      (S.rep (G.yClass S)))
    (c : S.rep (G.yClass S) ⟶ (pushforward G.V.toSquare.left).obj
      ((pushforward G.V.faceMap).obj M))
    (fac : alongSection i ≫ b = alongSection (G.surfaceIso S))
    (split : IsIso (chain (congrArg Over.Hom.left G.V.square_retract) c b)) :
    Function.Surjective (G.ordinaryRestriction S) := by
  have : Epi (alongSection i) := restriction_epi i (G.Q.line R.bundle)
  exact G.lift_ordinary S law _ (G.faceKernel i law cut).symm
    (subtract_euler G.V.p G.V.prod G.P G.Q G.S G.sep G.t law G.principal)
    miss b c fac split

end RowData
end
end ACSP.Arithmetic.Dihedral
