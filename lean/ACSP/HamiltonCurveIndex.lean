import ACSP.HamiltonCurveIndexCase
import ACSP.HamiltonCurvePower
import ACSP.QuotientAxisReturn

/-! # Theorem A from the intrinsic index results on elliptic powers

Use the same elliptic chart for the origin class, for the action on the
Picard group of the quotient, and for the entries of each polarization. -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

open Inversion Kernel TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous

variable {F D W₀ : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] [AddCommGroup W₀] [Module D W₀] [FiniteDimensional D W₀]
    {B : QuaternionModel F D} {H : Form D W₀} {σ : F →+* ℝ} {e : W₀} {a : F} {m : ℕ}
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W₀)


variable {k : Type} [Field k] {i : Fin 3 ⊕ Fin m}

variable [CharP k 2] [IsAlgClosed k]


open Hermitian.QuaternionModel.Hamilton Inversion.Integrality
variable {J₁ : Type} [Fintype J₁] [DecidableEq J₁]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J₁ ℚ F)
local notation "hnorm" => hamilton_positive_norm ha hb σ
local notation "ρ" => isometryDiagonal sig hnorm dim

section
open scoped Classical
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {X₀ : Type} [AddCommGroup X₀]
    (w : HamiltonCurve.Omega k)
    (basis : OddPlace.IntegerBasis b)
    (q : TateQuotient ((PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)).power
      (Signature.diagonal sig m)) X₀)

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectivePair ProjectivePair.Cech
open ProjectivePair.Cech.OddCohomology
open scoped CategoryTheory.MonObj
attribute [local instance] finite_matrix_torsionFree
variable [IsTotallyReal F] {P₀ : Type} [AddCommGroup P₀]
    {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left]
    {system : PicardSystem Z.left P₀}
    {products : PicardProducts Z}
set_option maxHeartbeats 24000000


open HamiltonCurve LocalFrameMap PicardSystem
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {C : Type} [AddCommGroup C]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    (R : PicardSystem E.left C)

open TateQuotient.CurveMap
variable {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsReduced Y.left]


open Index
local notation "tp" => PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w)
  basis (HamiltonCurve.torsion_bound k)
local notation "powerData₀" => PlaneTate.power tp (Signature.diagonal sig m)
local notation "h₀" => TateFactors.power (PlaneTate.factors (tp) (Signature.diagonal sig m)
  (q.integralRing w) (q.full w) 0)
local notation "proj₀" => TateQuotient.action q w (TateQuotient.projector q ha hb b (h₀) i)


variable {Y₀ : Over (Spec (CommRingCat.of k))} [GrpObj Y₀] [IsProper Y₀.hom]
    [AlgebraicGeometry.IsReduced Y₀.left]

theorem hamilton_curve_index
    (T : PicardProducts E)
    (j : Spec (CommRingCat.of (Pole.R k)) ⟶ E.left) [IsOpenImmersion j]
    (over : j ≫ E.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)))
    (pts : ∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (u (.ofAdd (.some x y h))).left)
    (p : ((Fin 3 ⊕ Fin m) × J₁) → (Y ⟶ E)) [∀ i, IsMonHom (p i)]
    (product : IsLimit (Fan.mk (f := fun _ : ((Fin 3 ⊕ Fin m) × J₁) => E) Y p))
    (y : J₁ × Complement i → (Y₀ ⟶ E)) [∀ l, IsMonHom (y l)]
    (part : IsLimit (Fan.mk (f := fun _ : J₁ × Complement i => E) Y₀ y))
    (π₀ : Y ⟶ Z) [IsMonHom π₀]
    (onto : Function.Surjective (onPoints π₀))
    (ker : pointKernel π₀ (labels u p product) = q.φ.ker)
    (quot : translationQuotient π₀ (labels u p product) q.φ.ker) :
    ∃ (v : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
      (back : ((Fin 3 ⊕ Fin m) × J₁) → (Z ⟶ E)),
      (∀ x, labels u p product (.ofAdd x) ≫ π₀ = v (.ofAdd (q.φ x))) ∧
      (∀ j (x : X₀), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j))) ∧
    ∃ O : OriginClass u R, Nonempty (TateQuotient.curveCharts u R.rep O.base) ∧
    ∃ embed : q.Dual →+ P₀, Function.Injective embed ∧
      (∀ j x, embed (q.dualCoordinate j x) = R.pullClass system (back j).left (O.delta x)) ∧
    ∃ (D : DoubledFamilies v (q.dualMaps w).ev (q.adjoint w) embed system products)
      (f : q.integralRing w → (Z ⟶ Z))
      (law : ∀ h x, v (.ofAdd x) ≫ f h = v (.ofAdd (q.action w h x))),
        Nonempty (TateQuotient.FactorMaps i (labels u y part) (labels u p product) v (proj₀)) ∧
        curveIndexCase (i := i) sig dim ha hb b w basis q D f law O := by
  obtain ⟨v,back,hv,coord,O,⟨charts⟩,embed,inj,eq,D,f,law,maps,h⟩ :=
    hamilton_curve_power (i := i) sig dim ha hb b w basis q (system := system)
      (products := products) R T j over pts p product y part π₀ onto ker quot
  have realizes (s : Shift k) : O.realizes s.endomorphism := by
    obtain ⟨a,r⟩ := TateQuotient.CurveMap.generator u j over pts s
    exact ⟨a,TateQuotient.Divisor.fixes u R T charts s a r,r⟩
  let α := fun l => axis p product l ≫ π₀
  have inc (l) (x : Points k) : u (.ofAdd x) ≫ α l = v (.ofAdd (q.φ (Pi.single l x))) := by
    unfold α
    rw [← Category.assoc,on_axis,hv]
  let axes := q.axes_of_coordinates w v system embed O α back T
    (realizes w.left) (realizes w.right) inc coord eq
  exact ⟨v,back,hv,coord,O,⟨charts⟩,embed,inj,eq,D,f,law,maps,
    curveFactorCase.toIndex (i := i) sig dim ha hb b w basis q D f law O T charts axes h⟩

end
end HamiltonSplit
end
end ACSP.Arithmetic
