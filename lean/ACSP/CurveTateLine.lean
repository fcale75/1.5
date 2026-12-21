import ACSP.CurveTateBlocks

/-! # It suffices to identify the Tate action for one quaternion on one factor -/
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

variable {T : TatePower F I k (I × J)} (b : Basis J ℚ F)


structure LineTate (B : QuaternionModel F D) (b : Basis J ℚ F) (w : Omega k)
    (S : Choices B d) (T : TatePower F I k (I × J)) where
  line : ∀ v : OddPlace F, B.completed v.val →+ (J → Points k)
  row : ∀ (v : OddPlace F) (x : I → B.completed v.val) (i : I) (a : J),
    T.q (DFinsupp.single v (S.readRow v x)) (i,a) = line v (x i) a
  compatibility : ∀ (t : D) (n : ℕ) (u : Matrix J J ℍ[ℤ]),
    integerMatrix J u = n • singleMatrix B b t →
    ∀ (v : OddPlace F) (y : B.completed v.val),
    w.powerAction J u (line v y) =
      line v (n • (y * B.toLocal (algebraMap F (FieldAt v)) t))

theorem power_blocks (w : Omega k) (u : Matrix (I × J) (I × J) ℍ[ℤ])
    (x : I × J → Points k) (i : I) (a : J) :
    w.powerAction (I × J) u x (i,a) =
      ∑ j, w.powerAction J (block u i j) (fun t => x (j,t)) a := by
  change ∑ p : I × J, w.integral (u (i,a) p) (x p) = _
  rw [Fintype.sum_prod_type]
  rfl

variable {S b} (ha : B.a = -1) (hb : B.b = -1)

theorem LineTate.power (U : LineTate B b w S T) :
    PowerTate T w S (Hamilton.action b ha hb d) := by
  intro g n u eq v y
  obtain ⟨x,rfl⟩ := S.readRow_onto v y
  rw [← S.readRow_act,← map_nsmul (S.readRow v)]
  funext p
  obtain ⟨i,a⟩ := p
  rw [power_blocks,U.row,Pi.smul_apply,local_sum,Finset.smul_sum,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq' := U.compatibility (entry g i j) n (block u i j)
    (block_matrix ha hb b g n u eq i j) v (x j)
  have e : (fun t => T.q (DFinsupp.single v (S.readRow v x)) (j,t)) = U.line v (x j) :=
    funext (U.row v x j)
  rw [e,eq']


end
end ACSP.Arithmetic.HamiltonSplit

