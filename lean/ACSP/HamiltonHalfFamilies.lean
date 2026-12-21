import ACSP.HamiltonDiagonalAction
import ACSP.QuotientHalfPicard

/-! # Theorem A with integral matrices required only after doubling -/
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
    {embed : q.Dual →+ P₀} {products : PicardProducts Z}
    (families : DoubledFamilies v (q.dualMaps w).ev (q.adjoint w) embed system products)
    (g : q.integralRing w → (Z ⟶ Z))
    (act : ∀ u x, v (.ofAdd x) ≫ g u = v (.ofAdd (q.action w u x)))
set_option maxHeartbeats 24000000

local notation "D₁" => TateQuotient.dualMaps q w
local notation "N" => HalfFamilies.numerators v (DualMaps.ev (D₁)) (TateQuotient.adjoint q w) embed system products
local notation "tw" => DoubledFamilies.twice families
local notation "D₂" => DualMaps.halves (D₁) (N) (TateQuotient.halfPoint q) (tw) (TateQuotient.halfPoint_add q)
local notation "fam" => DoubledFamilies.complete (TateQuotient.halfPoint q) families (TateQuotient.halfPoint_add q) (TateQuotient.adjoint_twice q w)
local notation "d₂" => PrimeTate.halfDuality (Signature.diagonal sig m) b ha hb
      (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q families

local notation "dualPull" => PrimeTate.pullTwist (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q

local notation "classes" => PrimeTate.halfPicard (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q families g act

theorem hamilton_half_families :
    let pic := classes
    PicardRepresentatives v system.rep pic.inv
      (fun a => embed.comp ((D₂).ev (pic.hom a))) ∧
    (∀ u y, system.pullClass system (g u).left (embed y) = embed ((dualPull) u y)) ∧
    picardActionCase (i := i) sig dim ha hb b w basis q D₂ pic d₂ dualPull := by
  intro pic
  have faith := PrimeTate.half_evaluation (Signature.diagonal sig m) b ha hb
      (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q families
  refine ⟨(fam).representatives faith,
    PrimeTate.half_action (Signature.diagonal sig m) b ha hb
      (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q families g act,?_⟩
  refine picardActionCase_of_diagonal (i := i) sig dim ha hb b w basis q D₂ pic d₂ dualPull
    faith ?_ (AddEquiv.refl _) (fun j => (d₂).hom j j) (fun j => (d₂).matrix j j) ?_ (fun _ _ _ => rfl)
  · intro u
    exact pic.picard_pull_point (D₂).ev u (q.action w u) ((dualPull) u)
      (PrimeTate.halfPull (Signature.diagonal sig m) b ha hb
      (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q families g act u)
      (PrimeTate.halfPull_matrix (Signature.diagonal sig m) b ha hb
      (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q families g act u)
      (PrimeTate.halfPull_formula (Signature.diagonal sig m) b ha hb
      (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q families g act u)
  intro j x
  exact ((d₂).evaluate j j x).symm

end
end HamiltonSplit
end
end ACSP.Arithmetic
