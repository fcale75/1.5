import ACSP.HamiltonRationalSigns
import ACSP.HamiltonPullbacks

/-! # The integral endomorphisms used for the pullbacks -/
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
variable (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
local notation "α" => Hamilton.action b ha hb d
open Inversion HamiltonCurve
variable {O : Subring (Matrix (I × J) (I × J) Rational)} {S : Choices B d} {c : ℕ}

theorem OddTateTests.preserve_bundle
    (T : OddTateTests S α O) (h : SmallLevel S α O c)
    {k A P Y : Type} [Field k] [CharP k 2] [AddCommGroup A] [AddCommGroup P]
    (L₀ : Bundle O P A) (q : OddIsogeny k Y A) (M : P) (symm : L₀.pic.inv M = M)
    (j : ℕ) (pol : L₀.pic.polar M = (2^j : ℕ) • polarization b d)
    (g : Arithmetic.lattice δ S.box.level) :
    L₀.pull (T.units h g) M = M := by
  apply L₀.pic.preserve q _ (L₀.comm _) symm
  rw [L₀.polar,T.units_apply,pol,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun X : Mat => (2^j : ℕ) • X) (invariant ha hb b g.val)

variable [CharZero D] {k N Z X : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z] [AddCommGroup X]
    {E : Evaluation k N Z} {T : TateLevels F I k Z X}
local notation "Δ" => domain O α

def orderTate (A : OddTateTests S α O) (h : SmallLevel S α O c) (i : I)
    (proj : factorProjection J i ∈ O) (P : T.EvaluationPulls S E Δ) (pair : FinitePairing T S)
    (geo : ∀ (g : Δ) (a : OddIndex) (e : (S.denominators Δ).valid g a),
      a.n • (α) g.val⁻¹ ∈ O → Nonempty (T.Pullback S P g a e)) :
    TateData T P.action S i :=
  TateLevels.tateAction P pair (point_domain ha hb b O i proj) h.contains
    (fun g a e => geo g a e (A.cleared g a e))

end
end ACSP.Arithmetic.HamiltonSplit
