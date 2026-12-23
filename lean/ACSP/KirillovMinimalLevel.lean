import ACSP.KirillovTranslate

/-! # Nonnegative width and the minimal level

A negative width would give a spherical vector whose value at one is
zero. Successive diagonal translates would still be spherical and
vanish there, forcing the entire function to vanish. -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Topology Filter
namespace Model
variable (M : Model τ p)

variable [IsUltrametricDist P] {M} {x : Y} {l u : ℤ}

theorem bounds.at_zero (h : M.bounds x 0 (-1)) : M.direct x 0 = 0 := by
  have fix := (M.level_iff x 0).mpr
    ⟨h.1,h.2.1,fun i hi => h.2.2 i (by omega)⟩
  have mem : newLevel ‖p.val‖ 0 (swap P) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [swap]
    · simp [swap,det_fin_two]
    · simp [swap]
    simp [swap]
  have e := h.2.2 0 (by decide)
  simpa [dual,fix _ mem,direct] using e

theorem bounds.nonneg (h : M.bounds x l u) (ne : x ≠ 0) : l ≤ u := by
  by_contra! lt
  have all (j : ℕ) : vanishesBelow (M.direct x) (l+j) := by
    induction j with
    | zero => simpa using h.2.1
    | succ j ih =>
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ l+j by omega) with small|rfl
      · exact ih i small
      have a : M.bounds x (l+j) u := ⟨h.1,ih,h.2.2⟩
      have z := ((a.translate (-(l+j))).weaken (l' := 0) (u' := -1) (by omega) (by omega)).at_zero
      rwa [direct_move,zero_sub,neg_neg] at z
  obtain ⟨i,bad⟩ := M.direct_ne h.1 ne
  exact bad (all (i-l+1).toNat i (by omega))

def minimal (M : Model τ p) (y : Y) (m : ℕ) : Prop :=
  M.bounds y 0 m ∧ M.direct y 0 = 1 ∧
    ∀ x : Y, x ≠ 0 → ∀ l u : ℤ, M.bounds x l u → l+m ≤ u

theorem minimal_exists [ProperSpace P] [Nontrivial Y] (M : Model τ p) (sm : Smooth τ) :
    ∃ (m : ℕ) (y : Y), M.minimal y m := by
  classical
  let L (n : ℕ) := ∃ x : Y, x ≠ 0 ∧ M.bounds x 0 n
  have ex : ∃ n, L n := by
    obtain ⟨x,r,dx⟩ := M.direct_test sm
    obtain ⟨b,hb⟩ := M.dual_bound sm x
    refine ⟨(-b).toNat,x,?_,r,fun i hi => ?_,fun i hi => hb i (by omega)⟩
    · intro zero
      have t := dx 0
      simp [zero,direct] at t
    simp [dx,hi.ne]
  let m := Nat.find ex
  have least (x : Y) (ne : x ≠ 0) (l u : ℤ) (h : M.bounds x l u) : l+m ≤ u := by
    have lu := h.nonneg ne
    have le : m ≤ (u-l).toNat := Nat.find_min' ex
      ⟨_,move_ne ne (-l),(h.translate (-l)).weaken (by omega) (by omega)⟩
    omega
  obtain ⟨y,ny,r,d,e⟩ := Nat.find_spec ex
  have nz : M.direct y 0 ≠ 0 := by
    intro z
    have bad := least y ny 1 m ⟨r,fun i hi => ?_,e⟩
    · omega
    rcases lt_or_eq_of_le (show i ≤ 0 by omega) with neg|rfl
    · exact d i neg
    exact z
  let c := (M.direct y 0)⁻¹
  refine ⟨m,c • y,⟨fun t ht => by rw [map_smul,r t ht],fun i hi => ?_,fun i hi => ?_⟩,?_,least⟩
  · simp [direct,show M.f y (p^i) = 0 from d i hi]
  · have eq : M.dual (c • y) i = c * M.dual y i := by
      simp only [dual,map_smul,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq,e i hi,mul_zero]
  exact (show M.direct (c • y) 0 = c * M.direct y 0 by simp [direct]).trans (inv_mul_cancel₀ nz)

end Model
end
end ACSP.ClassSet.Kirillov
