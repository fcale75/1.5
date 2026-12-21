import ACSP.HamiltonCurvePicard
import ACSP.ReturnCurveDual

/-! # Theorem A with the map from the dual to the Picard group constructed -/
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
    {v : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)}
    {products : PicardProducts Z}
set_option maxHeartbeats 24000000


open HamiltonCurve LocalFrameMap PicardSystem
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {C : Type} [AddCommGroup C]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C}

theorem hamilton_curve_dual
    (O : OriginClass u R) (T : PicardProducts E)
    (left : O.realizes w.left.endomorphism) (right : O.realizes w.right.endomorphism)
    (axis : ((Fin 3 ⊕ Fin m) × J₁) → (E ⟶ Z))
    (back : ((Fin 3 ⊕ Fin m) × J₁) → (Z ⟶ E))
    (inc : ∀ j (x : Points k), u (.ofAdd x) ≫ axis j = v (.ofAdd (q.φ (Pi.single j x))))
    (coord : ∀ j (x : X₀), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))
    (charts : TateQuotient.curveCharts u R.rep O.base)
    (et : oddEtale Z) :
    ∃ embed : q.Dual →+ P₀, Function.Injective embed ∧
      (∀ j x, embed (q.dualCoordinate j x) = R.pullClass system (back j).left (O.delta x)) ∧
    ∃ (D : DoubledFamilies v (q.dualMaps w).ev (q.adjoint w) embed system products)
      (f : q.integralRing w → (Z ⟶ Z))
      (law : ∀ h x, v (.ofAdd x) ≫ f h = v (.ofAdd (q.action w h x))),
        curvePicardCase (i := i) sig dim ha hb b w basis q D f law := by
  have : Nonempty J₁ := by
    cases isEmpty_or_nonempty J₁ with
    | inl h =>
      have eq := b.sum_repr (1 : F)
      rw [Fintype.sum_empty] at eq
      exact (zero_ne_one eq).elim
    | inr h => exact h
  obtain ⟨embed,inj,comp,onto⟩ := q.invariant_dual v system O back T coord products
    axis inc charts et
  exact ⟨embed,inj,comp,hamilton_curve_picard (i := i) sig dim ha hb b w basis q O T
    left right axis back inc coord comp et inj onto⟩

end
end HamiltonSplit
end
end ACSP.Arithmetic
