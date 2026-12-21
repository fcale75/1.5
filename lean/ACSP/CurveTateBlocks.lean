import ACSP.CurveTateRows

/-! # The block belonging to one quaternion entry of an isometry -/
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
local notation "G" => Form.group (hermitian d B)
open SplitUnitary Inversion HamiltonCurve Sp Sp.Parameter Matrix
open scoped Classical
variable {k X : Type} [Field k] [CharP k 2] [AddCommGroup X]
    {S : Choices B d} {T₀ : TatePower F I k J} {w : Omega k}
    {ρ : (B.hermitian d).group →* Matrix J J Rational}

variable (S : Choices B d) (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "Cᵥ" => B.localModel (algebraMap F (FieldAt v))
local notation "Dᵥ" => B.completed v.val
local notation "dᵥ" => localDiagonal d (algebraMap F (FieldAt v))
local notation "Rᵥ" => standardRows (Cᵥ) (dᵥ) (Integral.δ (S.split v)) (Integral.adj (S.split v))
local notation "cᵥ" => S.scale v.val


def entry (g : G) (i j : I) : D := g.val (Pi.basisFun D I j) i

omit [DecidableEq I] in
theorem coordinate_sum (x : I → Dᵥ) :
    ∑ j, x j • Pi.basisFun (B.Local σᵥ) I j = x := by
  classical
  funext i
  simp [Finset.sum_apply,Pi.basisFun_apply,Pi.single_apply]

theorem local_sum (g : G) (x : I → Dᵥ) (i : I) :
    (B.localGroup d σᵥ g).val x i = ∑ j, x j * B.toLocal σᵥ (entry g i j) := by
  rw [← coordinate_sum v x] -- expand the source
  rw [map_sum,Finset.sum_apply,coordinate_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  rw [← basis_map (B.toLocal σᵥ) j,localGroup,extendGroup_point]
  rfl

def singleMatrix (B : QuaternionModel F D) (b : Basis J ℚ F) (t : D) : Matrix J J Rational :=
  Matrix.of fun i j => star (Hamilton.component B (b.coord i) (algebraMap F D (b j) * t))

def block (u : Matrix (I × J) (I × J) ℍ[ℤ]) (i j : I) : Matrix J J ℍ[ℤ] :=
  Matrix.of fun a b => u (i,a) (j,b)

variable (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)

theorem block_matrix (g : G) (n : ℕ) (u : Matrix (I × J) (I × J) ℍ[ℤ])
    (eq : integerMatrix (I × J) u = n • Hamilton.action b ha hb d g) (i j : I) :
    integerMatrix J (block u i j) = n • singleMatrix B b (entry g i j) := by
  apply Matrix.ext
  intro a c
  have e := congrArg (fun M : Matrix (I × J) (I × J) Rational => M (i,a) (j,c)) eq
  change integerQuaternion (u (i,a) (j,c)) =
    n • star (Hamilton.component B (b.coord a) (g.val (Hamilton.axis b (j,c)) i)) at e
  have ax : Hamilton.axis b (j,c) = algebraMap F D (b c) • Pi.basisFun D I j := by
    funext r
    simp [Hamilton.axis,Pi.basisFun_apply,Pi.single_apply]
  rw [ax,map_smul,Pi.smul_apply,smul_eq_mul] at e
  exact e


end
end ACSP.Arithmetic.HamiltonSplit

