import ACSP.CoordinatePullbacks
import ACSP.EllipticIndex

/-! # The full index comparison from the power and its quotient -/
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
set_option maxHeartbeats 4900000
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {D : Type} [AddCommGroup D] {R : PicardSystem E.left D} {origin : OriginClass u R}
    (sys : PicardSystem G.Z.left P₀)
    (lines : G.downstairs = sys.rep)
    (polar : coordinatePullbacks q w G.V₀ sys origin (fun a => A.matrix (C.hom a)))
    (p : (Fin 3 ⊕ Fin m) × I → (G.P ⟶ E)) [pMon : ∀ j, IsMonHom (p j)]
    (prod : IsLimit (Fan.mk (f := fun _ : (Fin 3 ⊕ Fin m) × I => E) G.P p))
    (coords : G.U = labels u p prod)

variable (V₁ : EllipticIndex origin w
  (fun j : I × (Fin 3 ⊕ Fin m) => CurveMap.axis p prod j.swap) G.Z)

def fullIndex : FullRepresented G where
  R := V₁.R
  Pic := V₁.Pic
  incl := V₁.incl
  data := V₁.data
  ρ := V₁.ρ
  inj := V₁.inj
  compat := V₁.compat
  pull := sys.pullClass V₁.index.power G.p.left
  natural := by
    intro a
    refine polar V₁.index.power (fun j : I × (Fin 3 ⊕ Fin m) => CurveMap.axis p prod j.swap)
      G.p Prod.swap ?_ (fun x => V₁.ρ (V₁.data.polar x)) V₁.entries a
    intro j x
    rw [← Category.assoc,on_axis,← coords,G.full]
  index := V₁.index
  classes := by
    intro a
    rw [lines]
    exact sys.comparison V₁.index.power G.p.left a

theorem fullIndex_principal (j : (Fin 3 ⊕ Fin m) × I) :
    let L := fullIndex G sys lines polar p prod coords V₁
    L.data.polar (R.pullClass L.index.power (p j).left origin.base) =
      L.incl (Matrix.single j.swap j.swap 1) :=
  V₁.principal j.swap (p j) (swap_projection p prod j)

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech
