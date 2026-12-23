import ACSP.DihedralLiftIndex

/-! # Projecting onto the first two coordinates splits the map of schemes -/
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
local notation "p₁" => (prod.fst : V.E ⨯ V.E ⟶ V.E)
local notation "p₂" => (prod.snd : V.E ⨯ V.E ⟶ V.E)

def toSquare : V.X ⟶ V.E ⨯ V.E :=
  prod.lift (V.p (.inl 0)) (V.p (.inl 1))

theorem square_retract : V.surface ≫ V.toSquare = 𝟙 _ := by
  apply prod.hom_ext
  · rw [Category.assoc,toSquare,prod.lift_fst,V.surface_proj,Category.id_comp]
    rfl
  rw [Category.assoc,toSquare,prod.lift_snd,V.surface_proj,Category.id_comp]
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
open Scheme.Modules BundleChain

theorem lift_ordinary (law : AbelianLaws d)
    {N : G.V.X.left.Modules} (r : G.Q.rep R.bundle ⟶ N) [Epi r]
    {a : C} (i : kernel r ≅ G.Q.rep a)
    (ne : coherentEuler G.V.X.hom (d.dim G.V.X) (G.Q.rep a) ≠ 0)
    (miss : ¬ Function.Surjective (onSections G.V.X.hom r ⊤))
    (b : N ⟶ (pushforward G.V.surface.left).obj (S.rep (G.yClass S)))
    (c : S.rep (G.yClass S) ⟶ (pushforward G.V.toSquare.left).obj N)
    (fac : r ≫ b = alongSection (G.surfaceIso S))
    (split : IsIso (chain (congrArg Over.Hom.left G.V.square_retract) c b)) :
    Function.Surjective (G.ordinaryRestriction S) := by
  let T := ShortComplex.mk _ _ (kernel.condition r)
  have ex : T.ShortExact := {
    exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel r) }
  have principal := (law.products G.V.p G.V.prod).principal G.P G.Q G.a G.principal
  exact restrict_onto (S := T) (Over.w G.V.surface) (Over.w G.V.toSquare)
    (congrArg Over.Hom.left G.V.square_retract) _ b c fac split
    (lift_by_index (law.index G.V.X) G.Q principal ex i ne miss)

end RowData
end
end ACSP.Arithmetic.Dihedral
