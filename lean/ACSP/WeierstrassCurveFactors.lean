import ACSP.FullCurveFactors
import ACSP.CubicWeierstrassLine
import ACSP.PicardFromCube
import ACSP.ProductPolarPull

/-! # Obtaining the elliptic curve factors from ordinary Picard systems

Use the product polarization and the pullback law for the coordinate
idempotents. The proof selects the origin class on the curve, builds
its section, and computes the individual polarizations. -/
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
    {C : Picard (q.integralRing w) P₀ A.matrix} {M : X.left.Modules}
    (G : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i h s₀ C X M)

open OddCohomology
set_option maxHeartbeats 2500000




attribute [local instance] FullPower.ringR FullPower.groupPic
variable (Q : FullPower G)
open HamiltonCurve Matrix
local notation "J₀" => (Fin 3 ⊕ Fin m) × I


open CategoryTheory.Limits
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left]
    {U U₂ U₃ : Type} [AddCommGroup U] [AddCommGroup U₂] [AddCommGroup U₃]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (P : PicardSystem E.left U)
    (P₂ : PicardSystem (E ⨯ E).left U₂)
    (P₃ : PicardSystem (E ⨯ E ⨯ E).left U₃)

set_option maxHeartbeats 4800000 in
omit [IsTotallyReal F] [IsProper X.hom] [IsReduced X.left] in
theorem exists_curveFactors
    (j : Spec (CommRingCat.of (Pole.R k)) ⟶ E.left) [IsOpenImmersion j]
    (over : j ≫ E.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)))
    (pts : ∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (c (.ofAdd (.some x y h))).left)
    (cube : PicardSystem.faces P₂ P₃)
    (power : PicardSystem G.P.left Q.Pic) (bundles : power.rep = Q.bundles)
    (down : ∀ L : G.Z.left.Modules, locallyFreeOne L → ∃ a, Nonempty (L ≅ G.downstairs a))
    (projection : J₀ → (G.P ⟶ E))
    (coords : ∀ (z : J₀ → Points k) i, G.U (.ofAdd z) ≫ projection i = c (.ofAdd (z i)))
    (keep : J₀ → (G.P ⟶ G.P))
    (coordinate : ∀ i l, keep i ≫ projection l = if l = i then projection l else 1)
    (natural : ∀ i L, Q.data.polar (power.pullClass power (keep i).left L) =
      Q.incl (Matrix.single i.swap i.swap 1) * Q.data.polar L *
        Q.incl (Matrix.single i.swap i.swap 1))
    (product : ∀ a : U, ∀ D : PointFrames E.hom (fun z => (c (.ofAdd z)).left) (P.rep a),
      ∀ s, D.ZeroLocus s → D.DividesAtZero s →
      Q.data.principal = ∑ i, P.pullClass power (projection i).left a) :
    Nonempty (CurveFactors G Q) := by
  have : JacobsonSpace E.left := LocallyOfFiniteType.jacobsonSpace E.hom
  obtain ⟨a,⟨H⟩⟩ := TateQuotient.origin_class c P.rep P.onto
    (TateQuotient.affineModel c j over pts)
  let D := OriginChart.pointFrames H (fun x => Over.w (c (.ofAdd x)))
    (TateQuotient.group_closed_points c)
  obtain ⟨s,hs⟩ := OriginChart.exists_section H D
  refine ⟨{
    E := E
    points := c
    Pic := U
    line := P.rep
    neg := P.pullClass P (inverseMap E)
    diff := P.difference P₂ P₃ cube c
    reps := P.representatives P₂ P₃ cube c
    base := a
    values := P.values P₂ P₃ cube a
    pullbacks := P.pullbacks P₂ P₃ cube a
    charts := H
    projection := projection
    coords := coords
    pull := fun i => P.pullClass power (projection i).left
    projClass := ?_
    principal := fun i => P.coordinate_polar power projection a Q.data.principal
      (product a D s (OriginChart.zero_locus H D hs) (OriginChart.simple_zero H D hs))
      Q.data.polar Q.data.product_eq Q.incl i i.swap (keep i) (coordinate i) (natural i)
    faithful := ?_
    represent := ?_ }⟩
  · intro i t
    rw [← bundles]
    exact ⟨P.comparison power _ _⟩
  · rw [← bundles]
    exact power.faithful
  · intro r _
    apply down
    intro x
    obtain ⟨V,hv,v,fr⟩ := P.line a (r.left x)
    exact ⟨r.left ⁻¹ᵁ V,hv,_,inverseImage_frame r.left fr⟩

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech
