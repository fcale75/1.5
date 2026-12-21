import ACSP.IntegralAway
import ACSP.UnitaryTranslations

/-!
# Integral entries at both places over a split prime

For the standard form the Gram matrix is its own inverse. The
conjugate matrix is the inverse transpose, multiplied by the
similitude and with the rows and columns reversed.
-/
namespace ACSP.Picard.Sim
open Matrix Shear NumberField IsDedekindDomain Auxiliary QuasiSplit
open scoped Matrix
noncomputable section
variable {E I : Type} [Field E] {t q : ℕ} [Fact t.Prime]
local notation "O" => PadicInt.subring t

theorem valuation_of_bound [NumberField E] (σ : E →+* ℚ_[t]) (x : E) (h : ‖σ x‖ ≤ 1) :
    (EmbeddingPrime.place σ).valuation E x ≤ 1 := by
  obtain ⟨n,d,e⟩ := (EmbeddingPrime.place σ).exists_primeCompl_mul_eq_or_mul_eq x
  rcases e with e|e
  · have eq := congrArg ((EmbeddingPrime.place σ).valuation E) e
    rw [map_mul,(HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr d.property,mul_one] at eq
    exact eq.trans_le ((EmbeddingPrime.place σ).valuation_le_one n)
  have w := congrArg (fun a => ‖σ a‖) e
  rw [map_mul,norm_mul,EmbeddingPrime.unit σ d.val d.property] at w
  have eq := w.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (EmbeddingPrime.integral σ n))
  exact (EmbeddingPrime.of_norm_one σ x (le_antisymm h eq)).le

theorem split_integral {σ : I → E →+* ℚ_[t]} {x : Pairs E}
    (h : atSplit σ (fun _ => 1) x ∈ fullLevel t I q) (i : I) (j l : Fin 3) :
    σ i (x.2.val j l) ∈ O := by
  obtain ⟨A,e⟩ := (mem_full.mp h).2 i
  change (MulAut.conj 1 (GeneralLinearGroup.map (σ i) x.2)).val = _ at e
  rw [map_one] at e
  change (GeneralLinearGroup.map (σ i) x.2).val = _ at e
  change (GeneralLinearGroup.map (σ i) x.2).val j l ∈ O
  rw [e,entry]
  exact (1 + (t : O)^(2*q+2) • A : Mat O) j l |>.property

local notation "H" => witt (1 : E)

theorem witt_square : H * H = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witt,Matrix.mul_apply,Fin.sum_univ_succ]

variable [StarRing E] [Algebra ℚ E]

theorem conjugate_entries (x : GU H) :
    (starRingEnd E).mapMatrix x.val.2.val =
      (algebraMap ℚ E x.val.1.val) • (H * (x.val.2⁻¹).valᵀ * H) := by
  have eq := congrArg (fun Y => H * (x.val.2⁻¹).valᵀ * Y)
    (show preservesUpTo H x.val from x.property)
  rw [← mul_assoc,← mul_assoc,mul_assoc H _ x.val.2.valᵀ,← transpose_mul,
    ← Units.val_mul,mul_inv_cancel,Units.val_one,transpose_one,mul_one,witt_square,one_mul,Matrix.mul_smul] at eq
  exact eq

theorem split_star_integral {σ : I → E →+* ℚ_[t]} {x : GU H}
    (h : atSplit σ (fun _ => 1) x.val ∈ fullLevel t I q) (i : I) (j l : Fin 3) :
    σ i (star (x.val.2.val j l)) ∈ O := by
  have inv : atSplit σ (fun _ => 1) x.val⁻¹ ∈ fullLevel t I q := by
    rw [map_inv]
    exact Subgroup.inv_mem _ h
  have c : σ i (algebraMap ℚ E x.val.1.val) ∈ O := by
    have m := (full_units h).1
    change ‖algebraMap ℚ ℚ_[t] x.val.1.val‖ = 1 at m
    rw [show σ i (algebraMap ℚ E x.val.1.val) = algebraMap ℚ ℚ_[t] x.val.1.val by simp]
    exact m.le
  have w (u v) : σ i (H u v) ∈ O := by
    fin_cases u <;> fin_cases v <;> simp [witt]
  change σ i ((starRingEnd E).mapMatrix x.val.2.val j l) ∈ O
  rw [conjugate_entries,Matrix.smul_apply,smul_eq_mul,map_mul]
  apply (O).mul_mem c
  rw [Matrix.mul_apply,map_sum]
  apply (O).sum_mem
  intro u _
  rw [map_mul]
  apply (O).mul_mem _ (w _ _)
  rw [Matrix.mul_apply,map_sum]
  apply (O).sum_mem
  intro v _
  rw [map_mul]
  exact (O).mul_mem (w _ _) (split_integral inv i u v)

end
end ACSP.Picard.Sim
