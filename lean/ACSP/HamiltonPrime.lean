import ACSP.HamiltonLevel
import ACSP.FromLifts
import ACSP.AmbientPlane

/-! # The rational prime and the local tower in the Hamilton case -/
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

namespace OddPlace
variable (v : OddPlace F)
local notation "κ" => (𝓞 F) ⧸ v.val.asIdeal

abbrev p := ringChar κ

theorem prime : v.p.Prime := CharP.char_is_prime κ v.p

theorem over : (v.p : 𝓞 F) ∈ v.val.asIdeal := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_natCast]
  exact CharP.cast_eq_zero κ v.p

theorem odd : Odd v.p := by
  apply v.prime.odd_of_ne_two
  intro h
  have mem := v.over
  rw [h,Nat.cast_ofNat] at mem
  exact v.property mem

theorem decay : ‖(v.p : FieldAt v)‖ < 1 := by
  have h := (FinitePlace.norm_lt_one_iff_mem F v.val _).mpr v.over
  change ‖algebraMap F (FieldAt v) (algebraMap (𝓞 F) F (v.p : 𝓞 F))‖ < 1 at h
  rw [map_natCast,map_natCast] at h
  exact h

theorem nonzero (k : Type) [Field k] [CharP k 2] : (v.p : k) ≠ 0 := by
  obtain ⟨n,h⟩ := v.odd
  rw [h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,CharTwo.two_eq_zero,
    zero_mul,zero_add]
  exact one_ne_zero

end OddPlace

namespace Choices
variable [CharZero D] (S : Choices B d) (i : I) (v : OddPlace F)

def tower : (S.product i).Local v where
  cont := (S.place v).pr
  bounded g a b := by
    rw [Valued.toNormedField.norm_le_one_iff]
    exact S.integral i v g.val g.property a b
  u := v.p
  nz := Nat.cast_ne_zero.mpr v.prime.ne_zero
  small := v.decay

theorem prime_level (g : lattice (FiniteIsometries.diagonal B d) (S.level i)) (n : ℕ) :
    g ∈ Levels.GroupAt (Levels.inclusion (lattice (FiniteIsometries.diagonal B d) (S.level i)))
      (atPlace (FiniteIsometries.diagonal B d) (S.level i) (S.compact_level i) ((S.product i).w v))
      (OrderDual.toDual ((S.tower i v).levels.U n)) ↔
    ∀ a b, ‖((S.place v).factor.proj (FiniteIsometries.diagonal B d g.val)).val a b -
      (1 : Matrix (I ⊕ I) (I ⊕ I) (FieldAt v)) a b‖ ≤ ‖(v.p : FieldAt v)‖^n :=
  (S.tower i v).member _ _ g n

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
