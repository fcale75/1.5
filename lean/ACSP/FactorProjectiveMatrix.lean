import ACSP.FactorThetaSections
import ACSP.ProjectiveThetaAction

/-! # The initial theta action from a projective matrix

The action on classes is invertible. Its restriction to an invariant
finite-dimensional subspace is again invertible. Thus a scalar commutation
identity for this restriction gives the required conjugation on lifts.
-/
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
    {φ : P ⟶ Q} [IsMonHom φ] (coord : KernelCoordinates φ)  (f : O → (P ⟶ P))
local notation "c₀" => FiniteKernel.exponent k coord.R


structure FactorProjectiveMatrix (A : OddTateTests S α O) (h : SmallLevel S α O c₀)
    (V : T.EvaluationPulls S E Δ) (J₀ : Type) [Fintype J₀] [DecidableEq J₀] where
  basis : Basis J₀ k (T.level 1).space
  theta : ProjectiveTheta coord J₀
  cov : ∀ (g : Δ), (δ) g.val ∈ S.box.level →
    ∀ stable : ∀ z ∈ (T.level 1).space, V.action.classes g z ∈ (T.level 1).space,
      let Q := (LinearMap.toMatrixAlgEquiv basis
        ((V.action.classes g).toLinearMap.restrict stable)).map (algebraMap k coord.R)
      ∃ a : coord.Rˣ, Q * theta.M.val = a.val • (theta.M.val * Q)

variable [IsProper P.hom] [AlgebraicGeometry.IsReduced P.left] [IsAlgClosed k] [CharP k 2]
    {A : OddTateTests S (Hamilton.action b ha hb d) O} {h : SmallLevel S (Hamilton.action b ha hb d) O (FiniteKernel.exponent k coord.R)}
    {V : T.EvaluationPulls S E (domain O (Hamilton.action b ha hb d))} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [Nonempty J₀]
    {u : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P)}
    {ev : O →+* AddMonoid.End X} {f : O → (P ⟶ P)} (real : ∀ r, realizes u ev r (f r))


set_option maxHeartbeats 2400000 in
def FactorProjectiveMatrix.sections (only : Subsingleton (coord.R →ₐ[k] k))
    (a : FactorProjectiveMatrix ha hb b coord A h V J₀) :
    FactorThetaSections ha hb b A h V a.theta.threeRings J₀ where
  basis := a.basis
  sections := a.theta.sections
  action g hg stable := by
    let t := (V.action.classes g).toLinearMap.restrict stable
    let _ : FiniteDimensional k (T.level 1).space := Module.Finite.of_basis a.basis
    have inj : Function.Injective t := fun x y e =>
      Subtype.ext ((V.action.classes g).injective (congrArg Subtype.val e))
    have unit : IsUnit (LinearMap.toMatrixAlgEquiv a.basis t) :=
      ((LinearMap.isUnit_iff_ker_eq_bot t).mpr (LinearMap.ker_eq_bot.mpr inj)).map _
    apply a.theta.sectionsAction real only (A.level h ⟨g.val,hg⟩) a.basis t unit.unit unit.unit_spec
    obtain ⟨c,cov⟩ := a.cov g hg stable
    refine ⟨c,Units.ext ?_⟩
    change unit.unit.val.map (algebraMap k coord.R) * a.theta.M.val =
      Matrix.scalar J₀ c.val * a.theta.M.val * unit.unit.val.map (algebraMap k coord.R)
    rw [unit.unit_spec,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,Matrix.smul_mul,
      Matrix.one_mul,Matrix.smul_mul]
    exact cov

end
end ACSP.Arithmetic.HamiltonSplit
