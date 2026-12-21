import ACSP.PivotTranslations

/-! # One conjugate of a principal subgroup for all the translations

The entries in the pivot row are continuous on a compact set avoiding
a zero pivot. Multiplying this row off the diagonal by a sufficiently
large power of t brings all of them into the maximal ideal.
-/
namespace ACSP.Picard.Sim.Pivot
open Matrix Shear Filter Topology
open scoped Matrix Classical
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I : Type}
    (v : I) (a b : Fin 3) (m : ℕ)
local notation "F" => ℚ_[t]
local notation "G" => GroupAt ℚ_[t] I
local notation "x" => stepUnit ℚ_[t] m (1:ZMod t)
local notation "O" => PadicInt.subring t

theorem uniform_row {C : Set G} (cp : IsCompact C) (nz : ∀ g ∈ C, blockMap v g b a ≠ 0) :
    ∃ y : Fˣ, ∀ j, ∀ g ∈ C, (t:F)⁻¹ * (y.val *
      (((x).val - 1) * blockMap v g b j / blockMap v g b a)) ∈ O := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ j, ∀ g ∈ C, (t:F)⁻¹ * ((t:F)^n *
      (((x).val - 1) * blockMap v g b j / blockMap v g b a)) ∈ O by
    obtain ⟨n,hn⟩ := this.exists
    exact ⟨Units.mk0 _ (pow_ne_zero n (padic_nz t)),hn⟩
  rw [eventually_all]
  intro j
  let r : G → F := fun g => (t:F)⁻¹ * (((x).val-1) * blockMap v g b j / blockMap v g b a)
  have ct : ContinuousOn r C := continuousOn_const.mul
    ((continuousOn_const.mul ((block_cont v).matrix_elem b j).continuousOn).div
      ((block_cont v).matrix_elem b a).continuousOn nz)
  obtain ⟨B,hB⟩ := cp.exists_bound_of_continuousOn ct
  have lim := (padic_lim t).norm.mul_const B
  rw [norm_zero,zero_mul] at lim
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with n hn jg hjg
  rw [mul_left_comm]
  change ‖(t:F)^n * r jg‖ ≤ 1
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hB _ hjg) (norm_nonneg _)).trans (le_of_lt hn)

theorem diagonal_small : (t:F)⁻¹ * ((x).val - 1) ∈ O := by
  change (t:F)⁻¹ * (1 + (t:F)^(2*m+1) * (↑(1:ZMod t).val:F) - 1) ∈ O
  rw [add_comm,add_sub_cancel_right,pow_succ',← mul_assoc,inv_mul_cancel_left₀ (padic_nz t)]
  have h (n : ℕ) : (n:F) ∈ O := by
    rw [← Subring.coe_natCast (O) n]
    exact Subtype.property _
  exact (O).mul_mem ((O).pow_mem (h t) _) (h _)

theorem row_conj (y : Fˣ) (g : G) (nz : blockMap v g b a ≠ 0)
    (small : ∀ j, (t:F)⁻¹ * (y.val *
      (((x).val - 1) * blockMap v g b j / blockMap v g b a)) ∈ O)
    (A : GL (Fin 3) F) (eq : A.val = R a b x (blockMap v g)) (i j : Fin 3) :
    (t:F)⁻¹ * ((diagGL (atIndex a y) * A * (diagGL (atIndex a y))⁻¹).val - 1) i j ∈ O := by
  rw [Matrix.sub_apply,diag_conj,eq]
  by_cases ij : i = j
  · subst j
    rw [mul_right_comm,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul,
      right_diag _ _ _ _ nz,Matrix.one_apply_eq]
    by_cases h : i = a
    · subst i
      simpa [atIndex] using diagonal_small (t := t) m
    simp [atIndex,h]
  rw [Matrix.one_apply_ne ij,sub_zero]
  by_cases ia : i = a
  · subst i
    simpa [atIndex,R,Matrix.one_apply_ne ij,Ne.symm ij] using small j
  simp [R,ia,Matrix.one_apply_ne ij]

theorem uniform_group {C : Set G} (cp : IsCompact C) (nz : ∀ g ∈ C, blockMap v g b a ≠ 0) :
    ∃ d : G, ∀ g ∈ C, ∀ A : G, A.1 = 1 →
      blockMap v A = R a b x (blockMap v g) → (∀ w, w ≠ v → blockMap w A = 1) →
      d * A * d⁻¹ ∈ P t I 0 := by
  obtain ⟨y,hy⟩ := uniform_row v a b m cp nz
  let d : G := (1,fun _ => diagGL (atIndex a y))
  refine ⟨d,fun g hg A one eq off => ⟨by simp [one],fun w => ?_⟩⟩
  have nt : ((t:O)^(0+1)).val ≠ 0 := by
    rw [pow_one,Subring.coe_natCast]
    exact padic_nz t
  apply principal_entry nt
  intro i j
  rw [pow_one,Subring.coe_natCast]
  by_cases e : w = v
  · subst w
    exact row_conj v a b m y g (nz _ hg) (fun j => hy j g hg) _ eq i j
  have h : A.2 w = 1 := Units.ext (off w e)
  simp [h]

end
end ACSP.Picard.Sim.Pivot
