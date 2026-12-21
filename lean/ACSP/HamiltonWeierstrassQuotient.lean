import ACSP.HamiltonWeierstrass
import ACSP.CurveQuotientMaps

/-! # Theorem A on the quotient of the Weierstrass power by the prescribed subgroup -/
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

theorem hamilton_weierstrass_quotient
    (T : PicardProducts E)
    (j : Spec (CommRingCat.of (Pole.R k)) ⟶ E.left) [IsOpenImmersion j]
    (over : j ≫ E.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)))
    (pts : ∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (u (.ofAdd (.some x y h))).left)
    (p : ((Fin 3 ⊕ Fin m) × J₁) → (Y ⟶ E)) [∀ i, IsMonHom (p i)]
    (product : IsLimit (Fan.mk (f := fun _ : ((Fin 3 ⊕ Fin m) × J₁) => E) Y p))
    (π₀ : Y ⟶ Z) [IsMonHom π₀]
    (onto : Function.Surjective (onPoints π₀))
    (ker : pointKernel π₀ (labels u p product) = q.φ.ker)
    (quot : translationQuotient π₀ (labels u p product) q.φ.ker) :
    ∃ (v : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
      (back : ((Fin 3 ⊕ Fin m) × J₁) → (Z ⟶ E)),
      (∀ x, labels u p product (.ofAdd x) ≫ π₀ = v (.ofAdd (q.φ x))) ∧
      (∀ j (x : X₀), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j))) ∧
    ∃ O : OriginClass u R, ∃ embed : q.Dual →+ P₀, Function.Injective embed ∧
      (∀ j x, embed (q.dualCoordinate j x) = R.pullClass system (back j).left (O.delta x)) ∧
    ∃ (D : DoubledFamilies v (q.dualMaps w).ev (q.adjoint w) embed system products)
      (f : q.integralRing w → (Z ⟶ Z))
      (law : ∀ h x, v (.ofAdd x) ≫ f h = v (.ofAdd (q.action w h x))),
        curvePicardCase (i := i) sig dim ha hb b w basis q D f law := by
  rw [q.ker] at ker quot
  obtain ⟨v,axis,back,hv,inc,coord,et,_⟩ := TateQuotient.CurveMap.maps q u p product π₀ onto ker quot
  exact ⟨v,back,hv,coord,hamilton_weierstrass (i := i) sig dim ha hb b w basis q
    R T j over pts axis back inc coord et⟩

end
end HamiltonSplit
end
end ACSP.Arithmetic

