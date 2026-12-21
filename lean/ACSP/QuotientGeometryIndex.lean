import ACSP.QuotientGeometry

/-! # Index one and the fixed point of inversion from the same quotient -/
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
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom] [IsReduced X.left]
variable {F I B V : Type} [Field F] [NumberField F] [IsTotallyReal F]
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

attribute [local instance] yg pg zg yp zp yr yc pm im bm jm rm ringR groupPic

variable {h : PowerTate W w S (Hamilton.action b ha hb (sig.diagonal m))}
    {s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m))}
    {C : Picard O P₀ A.matrix} {M : X.left.Modules}
    (G : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i h s₀ C X M)

set_option maxHeartbeats 3200000 in
def comparison [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X.left))]
    {o : X.left} {s : X.left ⟶ X.left} {L : X.left.Modules}
    (sq : TensorSquare L M) (D : Atlas X.left s o) :
    ComplementPullback X.hom M D sig b i := by
  let e₀ := q.action w (q.projector ha hb b h i)
  let ins := TateQuotient.insertOther (J := I) (k := k) i
  let g := q.otherMap ha hb b h i
  have eq (y) : (g y).val = q.φ (ins y) := rfl
  have square := summand_square G.V₀ e₀ G.j G.r G.split G.proj G.U G.u G.p G.inc
    q.φ ins g G.full G.pos eq
  let c := C.bundle s₀.f
  let bundle (N : G.Y.left.Modules) (t : G.Pic) := Nonempty (N ≅ G.upstairs t)
  have fourth : bundle ((Scheme.Modules.pullback (G.inc ≫ G.p ≫ G.r).left).obj M)
      (G.pull c) :=
    ⟨restrictedRepresentative (full := G.downstairs) (pull := G.pull)
      square G.classes G.restriction⟩
  have := G.zc
  have := OddCohomology.comm_of_split G.split
  exact ComplementPullback.of_quotient M D sq G.positive G.p G.inc G.back G.j G.r G.split G.u
    (G.affine _ _ fourth) ha hb h G.U G.V₀ G.full G.quot G.pos G.dropEq G.proj
    (SquareZero.odd_etale_reduced G.Y) (SquareZero.odd_etale_reduced X)
    s₀ C G.data G.ρ G.inj G.compat G.pull G.natural bundle fourth G.mumford

def point := pointInFullGroup G.V₀ G.j

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F]

theorem zero (x : Spec (CommRingCat.of k) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)
    (hz : G.point x = 0) : origin (identityPoint X) ∈ Set.range x :=
  pointInFullGroup_zero G.V₀ G.j G.r G.split x hx hz

theorem neg (x : Spec (CommRingCat.of k) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) :
    G.point (x ≫ inverseMap X) = -G.point x :=
  pointInFullGroup_neg G.V₀ G.j x hx

include G in
theorem only : OnlyOrigin X.hom (inverseMap X) (origin (identityPoint X)) :=
  only_origin q.isogeny G.point G.zero G.neg

end QuotientGeometry

end
end ACSP.Inversion.ProjectivePair.Cech
