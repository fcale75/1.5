import ACSP.FullEllipticIndex
import ACSP.PowerDegreeLaws
import ACSP.QuotientDualDegrees

/-! # Duality on the quotient from the two Picard schemes and isogeny degrees -/
namespace ACSP.Inversion.ProjectivePair.Cech
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField Module MonObj
open Hermitian Hermitian.QuaternionModel
noncomputable section
open LocalFrameMap Index Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
open ACSP.Inversion.Integrality
open ACSP.Arithmetic.HamiltonSplit

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
variable {F I B V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

variable {X₀ X₁ P₀ H₀ : Type}
    [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup P₀] [AddCommGroup H₀]
    {W : TatePower F (Fin 3 ⊕ Fin m) k ((Fin 3 ⊕ Fin m) × I)}
    {q : TateQuotient W X₀}
    [CharZero B] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {B₀ : QuaternionModel F B} {ha : B₀.a = -1} {hb : B₀.b = -1}
    {w : HamiltonCurve.Omega k} {sig : Signature H σ e a}
    {S : Choices B₀ (sig.diagonal m)} {b : Basis I ℚ F} {i : Fin 3 ⊕ Fin m}
    {A : DualMaps F (Fin 3 ⊕ Fin m) k X₀ X₁ H₀
      (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
    {O : Subring (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
namespace QuotientGeometry

attribute [local instance] yg pg zg zc yp zp yr yc pm im bm jm rm ringR groupPic

variable {h : PowerTate W w S (Hamilton.action b ha hb (sig.diagonal m))}
    {s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m))}
    {C : Picard (q.integralRing w) P₀ A.matrix} {M : X.left.Modules}
    (G : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i h s₀ C X M)

open CategoryTheory.Limits Projection TateQuotient HamiltonCurve PicardSystem CurveMap
attribute [local instance] EllipticIndex.ringR EllipticIndex.groupPic
  FullRepresented.ringR FullRepresented.groupPic
set_option maxHeartbeats 9700000
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {D : Type} [AddCommGroup D] {R : PicardSystem E.left D} {origin : OriginClass u R}
    (sys : PicardSystem G.Z.left P₀)
    (lines : G.downstairs = sys.rep)
    (polar : coordinatePullbacks q w G.V₀ sys origin (fun a => A.matrix (C.hom a)))
    (p : (Fin 3 ⊕ Fin m) × I → (G.P ⟶ E)) [pMon : ∀ j, IsMonHom (p j)]
    (prod : IsLimit (Fan.mk (f := fun _ : (Fin 3 ⊕ Fin m) × I => E) G.P p))
    (coords : G.U = labels u p prod)

variable [IsProper G.P.hom] [AlgebraicGeometry.IsIntegral G.P.left]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (V₁ : EllipticIndex origin w
      (fun j : I × (Fin 3 ⊕ Fin m) => CurveMap.axis p prod j.swap) G.Z)

    [AlgebraicGeometry.IsIntegral G.Z.left]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom] [IsReduced Y.left]
    {B₁ B₂ : Type} [AddCommGroup B₁] [AddCommGroup B₂]
attribute [local instance] PowerDegrees.hom RepresentedIndex.b

theorem fullIndex_degrees (D₀ : SelectedGeometry G)
    (embed : X₁ →+ P₀) (products : PicardProducts G.Z)
    (reps : PicardRepresentatives G.V₀ sys.rep C.inv (fun a => embed.comp (A.ev (C.hom a))))
    (T : PicardProducts E)
    (ell : closedDual u (originEmbedding origin T) T R.rep)
    (v : Multiplicative X₁ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (dual : closedDual v embed products sys.rep)
    (Q : PicardSystem Y.left B₁) (N : PicardSystem (E ⨯ Y).left B₂)
    (d : X₁ →+ (((Fin 3 ⊕ Fin m) × I) → Points k))
    (restrict : ∀ j y, sys.pullClass R (CurveMap.axis p prod j ≫ G.p).left (embed y) =
      origin.delta (d y j))
    (laws : PowerDegrees p prod (Equiv.prodComm _ _) V₁ sys embed v) :
    let L := fullIndex G sys lines polar p prod coords V₁
    Nonempty (DualDegrees G ((L.cohomology G).toPower G) v) := by
  intro L
  obtain ⟨g,mg,hg⟩ := dual_product origin T p prod ell dual.inclusion Q N G.p d restrict
  choose f hf using fun a => dual.associated reps sys.onto a
  have mf (a) : IsMonHom (f a) :=
    SquareZero.hom_of_labels G.V₀ v _ (A.ev (C.hom a)) (hf a)
  have cover := G.full_cover D₀
  refine ⟨{ associated := f, action := hf, dual := g, endo := laws.endo,
            adjoint := ?_, degree := laws.degree, length := laws.length,
            middle := laws.middle, power := laws.power, agree := laws.agree,
            positive := V₁.index.euler.positive G.p cover.1 cover.2.1 cover.2.2,
            pre := laws.pre G.p (by infer_instance), post := ?_ }⟩
  · intro a
    refine laws.adjoint restrict hg a (u := G.V₀) (δ := A.ev (C.hom a)) ?_ (f a) (hf a)
    intro x
    have eq := (sys.pull_iff sys (rightTranslate (G.V₀ (.ofAdd x))).left a
      (a + embed (A.ev (C.hom a) x))).mpr (reps.translate a x)
    rw [eq,add_sub_cancel_left]
  intro t mt
  exact (laws.post t mt g mg).trans (congrArg (laws.middle t * ·) (laws.degree_dual restrict hg cover))

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech
