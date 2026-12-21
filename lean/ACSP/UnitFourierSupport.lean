import ACSP.UnitFrequencies

/-! # The Fourier transform of a matrix coefficient restricted to the units -/
namespace ACSP.OddDivision
open ClassSet Picard IsUltrametricDist Metric
noncomputable section
variable {D : Type} [NormedDivisionRing D] {δ : ℝ}

open Weil
variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    {τ : Dˣ →* E ≃ₗ[k] E}

variable (χ : D →+ Additive kˣ)

variable (τ : Dˣ →* E ≃ₗ[k] E) (x : E) (l : E →ₗ[k] k)

def unitSum (S : UnitReps D δ) (y : D) : k :=
  ∑ i, (χ ((S.rep i).val * y)).toMul.val * l (τ (S.rep i) x)

/-- Nonvanishing of the Fourier integral, using equal small balls on which
both factors are constant. Normalization by the volume of a ball is immaterial. -/
def unitSupport (y : D) : Prop :=
  ∃ (δ : ℝ) (S : UnitReps D δ), 0 < δ ∧ δ ≤ 1 ∧
    (∀ u : Dˣ, ‖u.val-1‖ < δ → τ u = 1) ∧
    (∀ w : D, ‖w‖ < δ → χ (w*y) = 0) ∧ unitSum χ τ x l S y ≠ 0

variable {χ τ x l} {d : Dˣ} [IsUltrametricDist D]

theorem unitSupport.high {y : D} (h : unitSupport χ τ x l y)
    (last : LastUnit τ d) (z : D) (nz : χ z ≠ 0) :
    ‖d.val-1‖ * ‖y‖ ≤ ‖z‖ := by
  obtain ⟨δ,S,_,_,ker,triv,ne⟩ := h
  have le : δ ≤ ‖d.val-1‖ := le_of_not_gt fun lt => last.moves (ker _ lt)
  by_contra! lt
  have py := pos_of_mul_pos_right ((norm_nonneg z).trans_lt lt) (norm_nonneg _)
  let w := z * y⁻¹
  have small : ‖w‖ < ‖d.val-1‖ := by
    unfold w
    rw [norm_mul,norm_inv,← div_eq_mul_inv,div_lt_iff₀ py]
    exact lt
  obtain ⟨p,hp⟩ := S.shift (small.trans last.principal)
  have eq : unitSum χ τ x l S y = (χ z).toMul.val * unitSum χ τ x l S y := by
    unfold unitSum
    rw [Finset.mul_sum]
    symm
    apply Fintype.sum_equiv p
    intro i
    have u : τ (S.rep i) = τ (S.rep (p i)) := by
      apply last.near (S.norm _)
      have a := (norm_add_le_max _ _).trans_lt (max_lt
        (show ‖(S.rep i).val - ((S.rep i).val + w)‖ < ‖d.val-1‖ by
          simpa using small) ((hp i).trans_le le))
      rwa [sub_add_sub_cancel] at a
    have a := triv _ (hp i)
    rw [sub_mul,add_mul,show w * y = z from inv_mul_cancel_right₀ (norm_pos_iff.mp py) z,
      map_sub,sub_eq_zero,map_add,add_comm] at a
    rw [u,← a,← mul_assoc]
    rfl
  apply nz
  have he : (χ z).toMul.val = 1 := mul_right_cancel₀ ne (eq.symm.trans (one_mul _).symm)
  exact congrArg Additive.ofMul (show (χ z).toMul = 1 from Units.ext he)

theorem unitSupport.low {y : D} (h : unitSupport χ τ x l y)
    (last : LastUnit τ d) (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (z : D) (triv : ∀ t : D, ‖t‖ < ‖z‖ → χ t = 0) :
    ‖z‖ ≤ ‖d.val-1‖ * ‖y‖ := by
  obtain ⟨δ,S,_,_,ker,_,ne⟩ := h
  have le : δ ≤ ‖d.val-1‖ := le_of_not_gt fun lt => last.moves (ker _ lt)
  by_contra! lt
  apply ne
  apply last.cancel irr S le (fun i => (χ ((S.rep i).val * y)).toMul.val) _ x l
  intro i j hij
  have a := triv (((S.rep i).val-(S.rep j).val)*y) (by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hij (norm_nonneg _)).trans_lt lt)
  rw [sub_mul,map_sub,sub_eq_zero] at a
  rw [a]

theorem unitSupport.exists [ProperSpace D] (last : LastUnit τ d) (lx : l x ≠ 0)
    (z : D) (nz : χ z ≠ 0) (triv : ∀ t : D, ‖t‖ < ‖z‖ → χ t = 0) :
    ∃ y, unitSupport χ τ x l y := by
  have positive := last.pos
  have pz : 0 < ‖z‖ := norm_pos_iff.mpr fun e => nz (e ▸ map_zero χ)
  obtain ⟨S⟩ := unit_reps (D := D) positive
  have b : ∃ i, l (τ (S.rep i) x) ≠ 0 := by
    obtain ⟨i,h⟩ := S.cover 1 norm_one
    have e := last.near (S.norm i) h
    exact ⟨i,by rw [← e,map_one]; exact lx⟩
  obtain ⟨y,hy,ne⟩ := S.nonzero χ (div_pos pz positive) z nz
    (by rw [mul_div_cancel₀ _ positive.ne']) _ b
  refine ⟨y,_,S,positive,le_of_lt last.principal,last.closer,?_,ne⟩
  intro w hw
  apply triv
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_right hw (div_pos pz positive)).trans_eq (mul_div_cancel₀ _ positive.ne'))

end
end ACSP.OddDivision
