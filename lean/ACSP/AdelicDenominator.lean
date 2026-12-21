import ACSP.AdelicScalarInclusion
import ACSP.IntegerColumnTopology
import ACSP.IntegralMatrixTest
import ACSP.IdeleTopology

/-! # The compact open integral subring and common denominators -/
namespace ACSP.Picard.Sim.Away.Quadratic
open NumberField IsDedekindDomain Geometric Local Topology Filter
open scoped NumberField.AdeleRing TensorProduct Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] F
attribute [local instance] hausdorff
set_option maxHeartbeats 1100000

open HeightOneSpectrum Arithmetic.Principal FiniteIdeles
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
local notation "O" => 𝓞 F
local notation "ι" => algebraMap (𝓞 F) F
local notation "j" => algebraMap F 𝔸ᶠ[F]
variable (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "V" => v.adicCompletionIntegers F
local notation "i" => algebraMap F (v.adicCompletion F)

open Arithmetic.FiniteIsometries

def integralAdeles (F : Type) [Field F] [NumberField F] : Subring 𝔸ᶠ[F] where
  __ := FiniteIdeles.integral F
  zero_mem' := fun w => (w.adicCompletionIntegers F).zero_mem
  add_mem' hx hy w := add_mem (hx w) (hy w)
  neg_mem' hx w := neg_mem (hx w)

local notation "B" => integralAdeles F

theorem local_denominator (x : K) :
    ∀ᶠ m : ℕ in atTop, (m.factorial : K) * x ∈ V := by
  have lim : Tendsto (fun n : ℕ => (Arithmetic.FiniteIsometries.below v : K)^n * x) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (small_below v)).mul_const x
  have op : IsOpen (V : Set K) := Valued.isOpen_integer _
  obtain ⟨n,hn⟩ := (lim.eventually (op.mem_nhds (V).zero_mem)).exists
  have pos := (below_prime v).pos
  filter_upwards [eventually_ge_atTop ((Arithmetic.FiniteIsometries.below v)^n)] with m hm
  obtain ⟨b,hb⟩ := Nat.dvd_factorial (pow_pos pos n) hm
  rw [hb,Nat.mul_comm _ b,Nat.cast_mul,Nat.cast_pow,mul_assoc]
  exact mul_mem (natCast_mem (V) _) hn

theorem adelic_denominator (x : A) :
    ∀ᶠ m : ℕ in atTop, (m.factorial : A) * x ∈ B := by
  let W := {w : Pl | x w ∉ w.adicCompletionIntegers F}
  have fin : W.Finite := eventually_cofinite.mp x.eventually
  let _ := fin.fintype
  have h : ∀ᶠ m : ℕ in atTop, ∀ w : W, (m.factorial : w.val.adicCompletion F) * x w.val ∈
      w.val.adicCompletionIntegers F :=
    eventually_all.mpr fun w => local_denominator w.val (x w.val)
  filter_upwards [h] with m hm
  intro w
  change evalAt w ((m.factorial:A)*x) ∈ w.adicCompletionIntegers F
  rw [map_mul,map_natCast]
  by_cases hw : w ∈ W
  · exact hm ⟨w,hw⟩
  exact mul_mem (natCast_mem (w.adicCompletionIntegers F) _) (show x w ∈ w.adicCompletionIntegers F from not_not.mp hw)

def recipNat (F : Type) [Field F] [NumberField F] (n : ℕ+) : 𝔸ᶠ[F] :=
  algebraMap F 𝔸ᶠ[F] (n.val : F)⁻¹

theorem recipNat_cancel (n : ℕ+) : recipNat F n * (n.val : A) = 1 := by
  rw [recipNat,← map_natCast (j),← map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.ne_zero),map_one]

theorem recipNat_sep (z : A) (h : ∀ n, recipNat F n * z ∈ B) : z = 0 := by
  apply FiniteAdeleRing.ext
  intro w
  exact Arithmetic.IntegralRows.all_divisible w (z w) (fun n => h n w)

theorem recipNat_dvd {m n : ℕ+} (h : m.val ∣ n.val) (z : A)
    (hz : recipNat F n * z ∈ B) : recipNat F m * z ∈ B := by
  obtain ⟨r,hr⟩ := h
  have e : recipNat F m = (r:A) * recipNat F n := by
    calc
      _ = recipNat F m * ((n.val : A) * recipNat F n) := by
        rw [mul_comm (n.val : A),recipNat_cancel,mul_one]
      _ = _ := by rw [hr,Nat.cast_mul,← mul_assoc,← mul_assoc,recipNat_cancel,one_mul]
  rw [e,mul_assoc]
  exact mul_mem (natCast_mem (B) _) hz

end
end ACSP.Picard.Sim.Away.Quadratic

