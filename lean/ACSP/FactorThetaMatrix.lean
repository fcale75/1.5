import ACSP.FactorThetaSections
import ACSP.ThetaMatrixAction

/-! # The initial action from the matrix of one universal lift -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
variable (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
local notation "α" => Hamilton.action b ha hb d
open Inversion TensorProduct
variable {O : Subring (Matrix (I × J) (I × J) Rational)} {S : Choices B d} {c : ℕ}
    {k N Z X : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    [AddCommGroup X] {E : Evaluation k N Z} {T : TateLevels F I k Z X}
local notation "Δ" => domain O α
open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech.OddCohomology

variable {P Q : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj Q] [IsCommMonObj P]
    {φ : P ⟶ Q} [IsMonHom φ] (coord : KernelCoordinates φ) [IsLocalRing coord.R]
    (H : ThetaScheme φ) (f : O → (P ⟶ P))
local notation "c₀" => FiniteKernel.exponent k coord.R

structure FactorThetaMatrix (A : OddTateTests S α O) (h : SmallLevel S α O c₀)
    (V : T.EvaluationPulls S E Δ) (J₀ : Type) [Fintype J₀] [DecidableEq J₀] where
  basis : Basis J₀ k (T.level 1).space
  M : Matrix J₀ J₀ coord.R
  unit : IsUnit M
  law : H.productLaw coord M
  lift : ∀ (g : Δ) (hg : (δ) g.val ∈ S.box.level),
    H.LiftOver (f (A.units h ⟨g.val,hg⟩).val)
  cov : ∀ (g : Δ) (hg : (δ) g.val ∈ S.box.level),
    ∀ stable : ∀ z ∈ (T.level 1).space, V.action.classes g z ∈ (T.level 1).space,
      (lift g hg).intertwines coord M (LinearMap.toMatrixAlgEquiv basis
        ((V.action.classes g).toLinearMap.restrict stable))

variable [IsProper P.hom] [AlgebraicGeometry.IsReduced P.left] [IsAlgClosed k] [CharP k 2]
    {A : OddTateTests S (Hamilton.action b ha hb d) O} {h : SmallLevel S (Hamilton.action b ha hb d) O (FiniteKernel.exponent k coord.R)}
    {V : T.EvaluationPulls S E (domain O (Hamilton.action b ha hb d))} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    {u : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P)}
    {ev : O →+* AddMonoid.End X} (real : ∀ r, realizes u ev r (f r))

set_option maxHeartbeats 1200000 in
def FactorThetaMatrix.sections (a : FactorThetaMatrix ha hb b coord H f A h V J₀) :
    FactorThetaSections ha hb b A h V (H.threeRings coord) J₀ where
  basis := a.basis
  sections := H.sectionsOfMatrix coord a.M a.unit a.law
  action g hg stable := (a.lift g hg).sectionsAction coord a.M real a.unit a.law
    a.basis _ (a.cov g hg stable)

end
end ACSP.Arithmetic.HamiltonSplit
