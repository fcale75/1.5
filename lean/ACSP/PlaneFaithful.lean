import ACSP.PlaneBruhat

/-! # Faithfulness on the lifted plane when the torus splits -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

open ReflectionRoot
local notation "A" => ReflectionRoot.first (P := K) i
local notation "e" => basis K (Sum.inl i)

omit [CharZero K] [MeasurableSpace (GroupSp I K)] in
theorem x_column (t : K) : (x i t).val (.inl i) (.inr i) = t := by
  change (t • A) i i = _
  simp [ReflectionRoot.first]

omit [CharZero K] [MeasurableSpace (GroupSp I K)] in
theorem diagonal_column (a : Kˣ) (t : K) :
    act (h i a * x i t) e (.inl i) = a.val := by
  unfold act basis
  rw [mulVec_single_one]
  change ((h i a).val * fromBlocks 1 (t • A) 0 1 : Matrix (I ⊕ I) (I ⊕ I) K) (.inl i) (.inl i) = _
  rw [h_matrix,fromBlocks_multiply]
  simp [ReflectionRoot.first]

omit [CharZero K] [MeasurableSpace (GroupSp I K)] in
theorem big_column (s : K) (a : Kˣ) (t : K) :
    act (x i s * w i a * x i t) e (.inr i) = -a.inv := by
  unfold act basis
  rw [mulVec_single_one]
  change ((fromBlocks 1 (s • A) 0 1 : Matrix (I ⊕ I) (I ⊕ I) K) * (w i a).val * fromBlocks 1 (t • A) 0 1 : Matrix (I ⊕ I) (I ⊕ I) K)
    (.inr i) (.inl i) = _
  rw [w_matrix,fromBlocks_multiply,fromBlocks_multiply]
  simp [ReflectionRoot.first]

variable (tor : ∀ a b, T i c a * T i c b = T i c (a*b))
include tor

theorem plane_stabilizer {g : M} (hg : g ∈ planeGroup i c)
    (fix : act (proj g) e = e) : ∃ t, g = X i c t := by
  rcases bruhat i c tor hg with ⟨a,t,rfl⟩|⟨s,a,t,rfl⟩
  · rw [map_mul,proj_t,proj_x] at fix
    have one : a = 1 := Units.ext (by
      change a.val = 1
      rw [← diagonal_column i a t,fix]
      simp [basis])
    exact ⟨t,by rw [one,t_one,one_mul]⟩
  rw [map_mul,map_mul,proj_x,proj_x,proj_w] at fix
  have nz : -a.inv ≠ 0 := neg_ne_zero.mpr (a⁻¹).ne_zero
  exfalso
  apply nz
  rw [← big_column i s a t,fix]
  simp [basis]

theorem plane_faithful {g : M} (hg : g ∈ planeGroup i c) (id : proj g = 1) : g = 1 := by
  obtain ⟨t,rfl⟩ := plane_stabilizer i c tor hg (by rw [id,act_one])
  rw [proj_x] at id
  have zero : t = 0 := by
    rw [← x_column i t,id]
    change (1 : Matrix (I ⊕ I) (I ⊕ I) K) _ _ = _
    simp
  rw [zero,x_zero]

end RankOne

end
end ACSP.Sp

