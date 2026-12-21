import ACSP.DualKernelPoints
import ACSP.HamiltonChosenLevel

/-! # The theta commutator from evaluation on the dual -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X Y H V : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    [Field k] [CharP k 2] [IsAlgClosed k] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup V] {B : TatePower F I k J}

namespace DualMaps
variable {q : TateQuotient B X} {D : DualMaps F I k X Y H V}
    {u : ∀ v : OddPlace F, (ringAt v)ˣ} {n : ℕ} {f : H}


theorem OnLattices.multiple (h : D.OnLattices q u n f) (m : ℕ) :
    D.OnLattices q u (m*n) (m • f) := by
  constructor
  · intro v x y
    rw [map_nsmul,AddMonoidHom.nsmul_apply,← map_nsmul,← map_nsmul,h.at_place,
      mul_comm m n,mul_smul]
  intro v w ne x y
  rw [map_nsmul,AddMonoidHom.nsmul_apply,← map_nsmul,← map_nsmul,h.away v w ne]

variable {Z : Type} [AddCommGroup Z] [Module k Z]

/-- The commutator at level j is the Weil evaluation on f(x) and j² times
a rational Tate lift of y. Here f is the homomorphism attached to M. -/
def ThetaPairing (D : DualMaps F I k X Y H V) (U : TateLevels F I k Z X) (f : H) : Prop :=
  ∀ (j : OddIndex) (v : OddPlace F) x y (n : Vec I (FieldAt v)),
    (U.torsion j).label y = U.q v n → ∀ h : (j.n^2 : ℕ) • n ∈ standardGroup v,
    (U.level j).Pairing x.toMul y.toMul (D.test v ⟨_,h⟩ (D.ev f ((U.torsion j).label x))).toMul

theorem scale_character (v : OddPlace F) (a : (ringAt v)ˣ) (j e : ℕ)
    (m n : Vec I (FieldAt v)) :
    v.adjusted k 0 a (.ofAdd (Sp.form ((j^2 : ℕ) • n) ((2^e : ℕ) • m))) =
      v.adjusted k e a (.ofAdd ((j : FieldAt v)^2 * Sp.form n m)) := by
  rw [v.adjusted_apply,v.adjusted_apply,← Nat.cast_smul_eq_nsmul (FieldAt v),
    ← Nat.cast_smul_eq_nsmul (FieldAt v)]
  unfold Sp.form
  rw [mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_zero]
  congr 2
  ring

def OnLattices.weil {e : ℕ} (h : D.OnLattices q u (2^e) f)
    {U : TateLevels F I k Z X} (same : U.q = q.component)
    (comm : D.ThetaPairing U f) : WeilPairings U where
  exponent := e
  unit := u
  weil j v x y m n hx hy := by
    have hn : (j.n^2 : ℕ) • n ∈ standardGroup v := (q.component_zero _ _).mp
      (by rw [map_nsmul,← same,← hy,(U.torsion j).killed])
    have p := comm j v x y n hy hn
    rw [hx,same,h.at_place] at p
    rw [← scale_character]
    exact p

end DualMaps
end
end ACSP.Arithmetic.HamiltonSplit
