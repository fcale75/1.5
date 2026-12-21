import ACSP.HamiltonConclusion
import ACSP.CompletedIntegers

/-! # The actual powers of the prime ideal in the tower of Theorem A -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

open Kernel OddTower
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D] {R : Type} [Group R] {k : Type} [Field k] [CharP k 2]
    (S : Choices B d) (i : I) (v : OddPlace F) (ρ : R →* (FiniteIsometries.groups B d).H)

namespace Choices
set_option maxHeartbeats 700000
local notation "P" => FieldAt v


open IsLocalRing
local notation "O" => v.val.adicCompletionIntegers F

def idealTower : (S.product i).Local v where
  cont := (S.tower i v).cont
  bounded := (S.tower i v).bounded
  u := (LocalHamilton.uniformizer v.val).choose.val
  nz := by
    intro e
    have h := (LocalHamilton.uniformizer v.val).choose_spec.1
    rw [e,map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  small := by
    apply Valued.toNormedField.norm_lt_one_iff.mpr
    rw [(LocalHamilton.uniformizer v.val).choose_spec.1,
      ← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
    decide

theorem ideal_power_iff (n : ℕ) (x : FieldAt v) :
    ‖x‖ ≤ ‖(S.idealTower i v).u‖^n ↔
      ∃ y : O, y ∈ maximalIdeal (O)^n ∧ x = y.val := by
  have eq : Valued.v (S.idealTower i v).u = WithZero.exp (-1 : ℤ) :=
    (LocalHamilton.uniformizer v.val).choose_spec.1
  have mem (y : O) : y ∈ maximalIdeal (O)^n ↔ ‖y.val‖ ≤ ‖(S.idealTower i v).u‖^n := by
    rw [LocalHamilton.power,← norm_pow,Valued.toNormedField.norm_le_iff,map_pow,eq,
      ← WithZero.exp_nsmul,nsmul_eq_mul,mul_neg_one]
  constructor
  · intro h
    have hx : x ∈ O := Valued.toNormedField.norm_le_one_iff.mp
      (h.trans (pow_le_one₀ (norm_nonneg _) (S.idealTower i v).small.le))
    exact ⟨⟨x,hx⟩,(mem _).mpr h,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact (mem y).mp hy

theorem ideal_congruence (g : Arithmetic.lattice ρ (S.level i)) (n : ℕ) :
    g ∈ Levels.GroupAt (Levels.inclusion (Arithmetic.lattice ρ (S.level i)))
      (atPlace ρ (S.level i) (S.compact_level i) ((S.product i).w v))
      (OrderDual.toDual ((S.idealTower i v).levels.U n)) ↔
    ∀ a b, ∃ y : O, y ∈ maximalIdeal (O)^n ∧
      ((S.place v).factor.proj (ρ g.val)).val a b -
        (1 : Matrix (I ⊕ I) (I ⊕ I) (FieldAt v)) a b = y.val := by
  rw [(S.idealTower i v).member ρ (S.compact_level i) g n]
  exact forall_congr' fun _ => forall_congr' fun _ => S.ideal_power_iff i v n _

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
