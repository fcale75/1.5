import ACSP.KirillovConvolution

/-! # Construction of both inverse Euler polynomials

Expand the compact test on each side in diagonal translates of the
same minimal vector. Their coefficients give the two polynomials. -/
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

variable {M} {x y : Y} {l u : ℤ} {m : ℕ}

open Polynomial

theorem direct_step (M : Model τ p) (x y : Y) (c : ℂ) (n i : ℤ) :
    M.direct (x+c • move τ p n y) i = M.direct x i + c * M.direct y (i-n) := by
  have e := M.direct_sub x (move τ p n y) (-c) i
  simpa only [neg_smul,sub_neg_eq_add,neg_mul,direct_move] using e

theorem dual_step (M : Model τ p) (x y : Y) (c : ℂ) (n i : ℤ) :
    M.dual (x+c • move τ p n y) i = M.dual x i + c * M.dual y (i+n) := by
  have e := M.dual_sub x (move τ p n y) (-c) i
  simpa only [neg_smul,sub_neg_eq_add,neg_mul,dual_move] using e

theorem minimal.direct_polynomial (h : M.minimal y m) (hx : M.bounds x 0 u) :
    ∃ A : Polynomial ℂ, ∀ i, convolve A (M.direct y) i = M.direct x i := by
  apply h.induction hx
  · exact ⟨0,by simp [convolve,direct]⟩
  rintro z ⟨A,eq⟩ n lo _ c
  refine ⟨A+monomial n.toNat c,fun i => ?_⟩
  rw [convolve_step,Int.toNat_of_nonneg lo,eq,direct_step]

theorem minimal.dual_polynomial (h : M.minimal y m) (hx : M.bounds x l m) (d : ℂ) :
    ∃ B : Polynomial ℂ, ∀ i, convolve B (M.dual y) i = d * M.dual x i := by
  apply h.induction hx
  · exact ⟨0,by simp [convolve,dual]⟩
  rintro z ⟨B,eq⟩ n _ hi c
  refine ⟨B+monomial (-n).toNat (d*c),fun i => ?_⟩
  rw [convolve_step,Int.toNat_of_nonneg (show 0 ≤ -n by omega),
    sub_neg_eq_add,eq,dual_step,mul_add,mul_assoc]

variable [IsUltrametricDist P] [ProperSpace P] [Nontrivial Y]

theorem minimal.direct_euler (h : M.minimal y m) (sm : Smooth τ) :
    ∃ A : Polynomial ℂ, A.coeff 0 = 1 ∧
      ∀ i : ℤ, normalized A (M.direct y) i = if i = 0 then 1 else 0 := by
  obtain ⟨z,r,test⟩ := M.direct_test sm
  obtain ⟨b,hb⟩ := M.dual_bound sm z
  have hz : M.bounds z 0 (-b) := ⟨r,fun i hi => by simp [test,hi.ne],by rwa [neg_neg]⟩
  obtain ⟨A,eq⟩ := h.direct_polynomial hz
  have unit := eq 0
  rw [convolve_first A h.1.2.1,h.2.1,mul_one,test,ite_eq_left rfl] at unit
  exact ⟨A,unit,fun i => (convolve_normal unit _ i).symm.trans ((eq i).trans (test i))⟩

theorem minimal.dual_euler (h : M.minimal y m) (sm : Smooth τ) :
    ∃ B : Polynomial ℂ, B.coeff 0 = 1 ∧
      ∀ i : ℤ, normalized B (M.dual y) i =
        M.dual y (-(m:ℤ)) * (if i = -(m:ℤ) then 1 else 0) := by
  obtain ⟨z,r,test⟩ := M.dual_test sm
  obtain ⟨b,hb⟩ := M.direct_bound sm z
  have hz : M.bounds z b 0 := ⟨r,hb,fun i hi => by simp [test,show i ≠ 0 by omega]⟩
  have hx := hz.translate (m:ℤ)
  rw [zero_add] at hx
  obtain ⟨B,eq⟩ := h.dual_polynomial hx (M.dual y (-(m:ℤ)))
  have unit := eq (-(m:ℤ))
  rw [convolve_first B h.1.2.2,dual_move,neg_add_cancel,test,ite_eq_left rfl,mul_one] at unit
  have one := mul_right_cancel₀ h.dual_ne (unit.trans (one_mul _).symm)
  refine ⟨B,one,fun i => ?_⟩
  rw [← convolve_normal one,eq,dual_move,test]
  simp only [eq_neg_iff_add_eq_zero]

end Model
end
end ACSP.ClassSet.Kirillov
