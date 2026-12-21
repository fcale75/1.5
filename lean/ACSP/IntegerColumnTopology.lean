import ACSP.IntegerColumnAtPlace
import ACSP.ParitySplitConductor

/-! # Integer levels separate adelic isometries -/
namespace ACSP.Arithmetic.IntegralRows
open Topology Filter Hermitian Hermitian.QuaternionModel Module NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)
variable [Fintype I] [DecidableEq I] (d : I → Fˣ)
local notation "H" => B.hermitian d
local notation "u" => embed B I
local notation "δ" => FiniteIsometries.diagonal B d
local notation "M" => FiniteIsometries.factors B d

local notation "U" => (LocalGroups.Box.level (standardBox B I d))
local notation "Γ" => lattice (FiniteIsometries.diagonal B d) (LocalGroups.Box.level (standardBox B I d))
open scoped Classical
variable (v : HeightOneSpectrum (𝓞 F))
local notation "K" => HeightOneSpectrum.adicCompletion F v
local notation "O" => HeightOneSpectrum.adicCompletionIntegers F v
local notation "f" => B.toLocal (algebraMap F (HeightOneSpectrum.adicCompletion F v))
local notation "Dᵥ" => B.completed v
local notation "Λ" => IntegralCoefficients.lattice B v
local notation "L" => FiniteIsometries.groups B d

open scoped NumberField.AdeleRing
open FiniteIsometries

theorem column_clopen (n : ℕ+) (x : T → ℤ) : IsClopen {g : U | column B I d n x g} := by
  let a (w : Pl) := algebraMap F (w.adicCompletion F) (n.val:F)⁻¹
  let b := {w : Pl | a w ∉ w.adicCompletionIntegers F}
  have fin : b.Finite := eventually_cofinite.mp (algebraMap F 𝔸ᶠ[F] (n.val:F)⁻¹).eventually
  let _ := fin.fintype
  have eq : {g : U | column B I d n x g} =
      ⋂ w : b, ⋂ i : I, {g : U | a w.val • difference B I d w.val g x i ∈
        IntegralCoefficients.lattice B w.val} := by
    ext g
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    refine ⟨fun h w i => h w.val i,?_⟩
    intro h w i
    by_cases hw : a w ∈ w.adicCompletionIntegers F
    · obtain ⟨c₀,c₁,c₂,c₃⟩ := difference_mem B I d w g x i
      exact ⟨mul_mem hw c₀,mul_mem hw c₁,mul_mem hw c₂,mul_mem hw c₃⟩
    exact h ⟨w,hw⟩ i
  rw [eq]
  apply isClopen_iInter_of_finite
  intro w
  apply isClopen_iInter_of_finite
  intro i
  have cl : IsClopen (IntegralCoefficients.lattice B w.val) :=
    ⟨(IntegralCoefficients.compact B w.val).isClosed,IntegralCoefficients.opened B w.val⟩
  exact cl.preimage ((difference_ct B I d w.val x i).const_smul (a w.val))

theorem all_divisible (z : K)
    (h : ∀ n : ℕ+, algebraMap F K (n.val:F)⁻¹ * z ∈ O) : z = 0 := by
  let p := below v
  have pos : 0 < p := (below_prime v).pos
  have small : ‖(p:K)‖ < 1 := small_below v
  by_contra ne
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small).eventually
    (gt_mem_nhds (norm_pos_iff.mpr ne))).exists
  have le : ‖algebraMap F K ((p^j : ℕ):F)⁻¹ * z‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr (h ⟨p^j,pow_pos pos _⟩)
  change ‖algebraMap F K ((p^j : ℕ):F)⁻¹ * z‖ ≤ 1 at le
  rw [map_inv₀,map_natCast,Nat.cast_pow,norm_mul,norm_inv,norm_pow,
    inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr pos.ne')) _),mul_one] at le
  exact hj.not_ge le

theorem difference_zero (g : U) (x : T → ℤ) (h : ∀ n, column B I d n x g) (i : I) :
    difference B I d v g x i = 0 := by
  apply QuaternionAlgebra.ext
  · exact all_divisible v _ (fun n => (h n v i).1)
  · exact all_divisible v _ (fun n => (h n v i).2.1)
  · exact all_divisible v _ (fun n => (h n v i).2.2.1)
  exact all_divisible v _ (fun n => (h n v i).2.2.2)

end
end ACSP.Arithmetic.IntegralRows
