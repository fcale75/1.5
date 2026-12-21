import ACSP.FrobeniusSample

/-! # Exact Frobenius proportions along a sequence of finite sets -/
namespace ACSP.FiniteIdeles
open Topology Filter NumberField IsDedekindDomain
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ω" => AlgebraicClosure F


/-- These sets need not be nested. For each fixed finite quotient
their proportions are exactly right from some point onwards. -/
theorem exact_samples (P : FrobeniusPlaces F) :
    ∃ C : Counting Pl, C.Positive Set.univ ∧
      ∀ {H : Type} [Group H] [Finite H] (p : Galois F →* H), Function.Surjective p →
        IsLocallyConstant p → ∀ B : Set H, (∀ x y, IsConj x y → x ∈ B → y ∈ B) →
        ∀ᶠ n in atTop, C.count n {v | p (P.frob v) ∈ B} * Nat.card H =
          Nat.card B * (C.total n : ℝ) := by
  obtain ⟨N,small⟩ := cofinal_subgroups F
  choose T gt prop using fun n => sample P (N n) n
  let C : Counting Pl :=
    { places := T
      total := fun n => (T n).card
      grows := tendsto_atTop_mono (fun n => (gt n).le) tendsto_id }
  refine ⟨C,?_,?_⟩
  · refine ⟨1/2,by norm_num,Eventually.frequently (Eventually.of_forall ?_)⟩
    intro n
    have h : 0 < ((T n).card : ℝ) :=
      Nat.cast_pos.mpr ((Nat.zero_le n).trans_lt (gt n))
    have e : C.count n Set.univ = ((T n).card : ℝ) := by simp [Counting.count,C]
    rw [e]
    change 1/2 * ((T n).card : ℝ) < _
    linarith
  intro H _ _ p onto lc B stable
  have op : IsOpen (p.ker : Set (Galois F)) := lc.isOpen_fiber 1
  filter_upwards [small _ (op.mem_nhds p.ker.one_mem)] with n hn
  exact prop n p onto hn B stable

theorem sample_counting (P : FrobeniusPlaces F) :
    ∃ C : Counting Pl, C.Positive Set.univ ∧ C.Chebotarev P.frob := by
  obtain ⟨C,pos,h⟩ := exact_samples P
  refine ⟨C,pos,?_⟩
  intro H _ _ p onto lc B stable δ lt
  filter_upwards [h p onto lc B stable] with n e
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr Nat.card_pos : (0:ℝ) < Nat.card H)
  rw [e,mul_right_comm δ]
  exact mul_le_mul_of_nonneg_right lt.le (Nat.cast_nonneg _)

end
end ACSP.FiniteIdeles
