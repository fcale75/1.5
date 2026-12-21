import ACSP.PolarizedIndexCover
import ACSP.FullQuotientEuler

/-! # Sheaf cohomology on the full power and the selected factor -/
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

attribute [local instance] yg pg zg zc yp zp yr yc pm im bm jm rm ringR groupPic

variable {h : PowerTate W w S (Hamilton.action b ha hb (sig.diagonal m))}
    {s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m))}
    {C : Picard (q.integralRing w) P₀ A.matrix} {M : X.left.Modules}
    (G : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i h s₀ C X M)

open OddCohomology
set_option maxHeartbeats 5500000




open CategoryTheory.Limits Projection

/-- The coordinate power of E, its maps into and out of the full power,
and general Picard, degree and index data. The pullback in `classes`
uses only the map into the full abelian variety. -/
structure SelectedCohomology (G : QuotientGeometry (sig := sig) (ha := ha) (hb := hb)
    i h s₀ C X M) where
  [pp : IsProper G.P.hom]
  [pi : AlgebraicGeometry.IsIntegral G.P.left]
  T : Over (Spec (CommRingCat.of k))
  [tg : GrpObj T]
  [tp : IsProper T.hom]
  [ti : AlgebraicGeometry.IsIntegral T.left]
  coordinates : Multiplicative (I → HamiltonCurve.Points k) ≃*
    (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T)
  insert : T ⟶ G.P
  project : G.P ⟶ T
  ins : ∀ x, coordinates (.ofAdd x) ≫ insert =
    G.U (.ofAdd (TateQuotient.insertSelected i x))
  proj : ∀ x, G.U (.ofAdd x) ≫ project = coordinates (.ofAdd (fun j => x (i,j)))
  R : Type
  Pic : Type
  [ringR : Ring R]
  [groupPic : AddCommGroup Pic]
  incl : Matrix I I ℤ →+* R
  data : PowerRR incl Pic
  ρ : R →+* Matrix I I Rational
  inj : Function.Injective ρ
  compat : ∀ B, ρ (incl B) =
    (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix B)
  pull : P₀ →+ Pic
  natural : ∀ L, let g := factorColumns (fun j : I => (i,j)) W.index
    ρ (data.polar (pull L)) = gᴴ * A.matrix (C.hom L) * g
  index : PolarizedIndex T (equalizer G.r (1 : G.Z ⟶ X)) data
  classes : ∀ a, (Scheme.Modules.pullback (insert ≫ G.p).left).obj (G.downstairs a) ≅
    index.power.rep (pull a)

/-- The isogeny from the full elliptic power. The bases in the endomorphism
ring list the field basis index first. The rational quotient coordinates
list the Hermitian index first. -/
structure FullCohomology (G : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i h s₀ C X M) where
  R : Type
  Pic : Type
  [ringR : Ring R]
  [groupPic : AddCommGroup Pic]
  incl : Matrix (I × (Fin 3 ⊕ Fin m)) (I × (Fin 3 ⊕ Fin m)) ℤ →+* R
  data : PowerRR incl Pic
  ρ : R →+* Matrix (I × (Fin 3 ⊕ Fin m)) (I × (Fin 3 ⊕ Fin m)) Rational
  inj : Function.Injective ρ
  compat : ∀ T, ρ (incl T) =
    (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix T)
  pull : P₀ →+ Pic
  natural : ∀ L, let g := factorColumns (Prod.swap (α := I) (β := Fin 3 ⊕ Fin m)) W.index
    ρ (data.polar (pull L)) = gᴴ * A.matrix (C.hom L) * g
  index : PolarizedIndex G.P G.Z data
  classes : ∀ a, (Scheme.Modules.pullback G.p.left).obj (G.downstairs a) ≅ index.power.rep (pull a)

attribute [local instance] FullPower.ringR FullPower.groupPic FullCohomology.ringR FullCohomology.groupPic
  SelectedCohomology.ringR SelectedCohomology.groupPic SelectedCohomology.tg SelectedCohomology.tp SelectedCohomology.ti

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
def SelectedCohomology.toGeometry (D : SelectedCohomology G) : SelectedGeometry G := by
  have := D.pi
  letI : GrpObj (equalizer G.r (1 : G.Z ⟶ X)) := by
    simpa only [pow_one] using PowerKernel.group G.r 1
  have := kernel_proper G.r G.j G.split
  have := SquareZero.comm_of_points D.coordinates
  exact { pp := D.pp, pr := inferInstance, T := D.T, tg := D.tg, tp := D.tp, tr := inferInstance,
          coordinates := D.coordinates, insert := D.insert, project := D.project,
          ins := D.ins, proj := D.proj, R := D.R, Pic := D.Pic, ringR := D.ringR,
          groupPic := D.groupPic, incl := D.incl, data := D.data, ρ := D.ρ,
          inj := D.inj, compat := D.compat, pull := D.pull, natural := D.natural,
          bundles := D.index.power.rep, classes := D.classes, mumford := D.index.cover }

variable [IsProper G.P.hom] [AlgebraicGeometry.IsIntegral G.P.left]

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
def FullCohomology.toPower (Q : FullCohomology G) : FullPower G := by
  have := SquareZero.comm_of_points G.U
  exact { R := Q.R, Pic := Q.Pic, ringR := Q.ringR, groupPic := Q.groupPic,
          incl := Q.incl, data := Q.data, ρ := Q.ρ, inj := Q.inj, compat := Q.compat,
          pull := Q.pull, natural := Q.natural, bundles := Q.index.power.rep,
          classes := Q.classes, mumford := Q.index.cover }

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
theorem FullCohomology.first (Q : FullCohomology G) : (Q.toPower G).mumford.firstDimension := by
  have := SquareZero.comm_of_points G.U
  exact Q.index.first

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech
