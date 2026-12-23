import ACSP.HurwitzEqualTraces

/-! # An invertible intertwining matrix from equality of traces -/
namespace ACSP.Hurwitz.SymplecticTrace
open Matrix Sp
noncomputable section
variable {I K Γ : Type} [Fintype I] [DecidableEq I] [Field K] [Group Γ]
local notation "M₀" => Matrix (I ⊕ I) (I ⊕ I) K
local notation "G₀" => GroupSp I K
local notation "V₀" => Vec I K
variable {ρ τ : Γ →* GroupSp I K}
    (full : Function.Surjective ρ)
    (eq : ∀ x, (ρ x).val.trace = (τ x).val.trace)

include full in
theorem intertwiner_unit {P : M₀} (nz : P ≠ 0)
    (comm : ∀ g, (τ g).val * P = P * (ρ g).val) : IsUnit P := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  by_contra ne
  have kill : P *ᵥ (x-y) = 0 := by rw [mulVec_sub,h,sub_self]
  apply nz
  apply Matrix.ext_of_mulVec_single
  intro i
  have bi : basis K i ≠ 0 := by
    intro e
    have a := congrFun e i
    simp [basis] at a
  obtain ⟨g,hg⟩ := RankOne.move_vector (sub_ne_zero.mpr ne) bi
  obtain ⟨a,rfl⟩ := full g
  change P *ᵥ basis K i = _
  unfold act at hg
  rw [← hg,mulVec_mulVec,← comm,← mulVec_mulVec,kill,mulVec_zero,zero_mulVec]

include full eq in
theorem intertwiner [Finite K] (j : I ⊕ I) :
    ∃ P : M₀, IsUnit P ∧ ∀ g, (τ g).val * P = P * (ρ g).val := by
  choose Y test using matching full eq j
  have nz : Y j ≠ 0 := by
    intro h
    have u := test j 1
    rw [h,mul_zero,trace_zero,map_one] at u
    exact zero_ne_one (u.trans (Matrix.one_apply_eq j))
  obtain ⟨m,hm⟩ := Function.ne_iff.mp nz
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hm
  let P : M₀ := Matrix.of fun r i => Y i r l
  have np : P ≠ 0 := fun h => hl (congrArg (fun A : M₀ => A m j) h)
  have comm (g : Γ) : (τ g).val * P = P * (ρ g).val := by
    apply Matrix.ext
    intro r i
    have a := congrArg (fun T : M₀ => T r l) (columns test (second_full full eq) g i)
    change ((τ g).val * Y i) r l = _
    rw [a,Matrix.sum_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  exact ⟨P,intertwiner_unit full np comm,comm⟩

end
end ACSP.Hurwitz.SymplecticTrace
