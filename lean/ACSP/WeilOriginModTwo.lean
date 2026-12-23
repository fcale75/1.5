import ACSP.WeilBoundedTrace
import ACSP.WeilPerfectReflection
import ACSP.WeilFourthSign

/-! On a perfect group preserving the integral lattice, evaluation
at zero on the image of the basic vector is one modulo (2). -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
open Schwartz
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P] [CharZero P]
    {E : Type} [NormedField E] [IsUltrametricDist E]
    {O : Subring P} {φ : Test E I P}
local notation "R" => Hecke.integers E
local notation "V" => Test E I P
variable {G : Type} [Group G] [Group.IsPerfect G]
set_option maxHeartbeats 1200000

variable {ψ : Multiplicative P →* Eˣ}
    {lc : IsLocallyConstant (fun t : P => ψ (.ofAdd t))}

omit [Fintype I] [DecidableEq I] [CharZero P] [IsUltrametricDist E] in
theorem Ball.maximum_bound (b : Ball O φ) : maximum φ ≤ 1 := by
  apply (maximum_le _ _).mpr
  intro x
  by_cases h : ∀ i, x i ∈ O
  · rw [b.1 _ h,norm_one]
  rw [b.2 _ h,norm_zero]
  exact zero_le_one

theorem Datum.origin_mod_two (D : Datum O lc φ)
    (T : G →* (V ≃ₗ[E] V)) (iso : ∀ g f, maximum (T g f) = maximum f)
    (ref : ∀ g f, reflect (T g f) = T g (reflect f))
    (g : G) : ∃ z : R, z.val = (T g φ).val 0 ∧ (2 : R) ∣ z - 1 := by
  have bd (u : G) (x : I → P) : ‖(T u φ).val x‖ ≤ 1 :=
    (le_maximum _ x).trans ((iso u φ).trans_le D.ball.maximum_bound)
  let r (u : G) : R := ⟨(T u φ).val 0,bd u 0⟩
  have one : r 1 = 1 := by
    apply Subtype.ext
    change (T 1 φ).val 0 = 1
    rw [map_one]
    exact D.ball.one
  refine ⟨r g,rfl,Theta.perfect_mod_two r one ?_ g⟩
  intro u v
  let f := T v φ - (r v).val • φ
  have even : reflect f = f := by
    unfold f
    rw [map_sub,ref,map_smul,D.even_ball]
  have zero : f.val 0 = 0 := by
    simp only [f,Submodule.coe_sub,Pi.sub_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,D.ball.one,smul_eq_mul,mul_one,r,sub_self]
  obtain ⟨h,eq,values⟩ := trace_with_values lc D.nt f even zero
  have small : maximum h ≤ 1 := by
    apply (maximum_le _ _).mpr
    intro x
    rcases values x with e|e
    · rw [e]
      change ‖(T v φ).val x - (r v).val * φ.val x‖ ≤ 1
      rw [sub_eq_add_neg]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      apply max_le (bd _ _)
      rw [norm_neg,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bd v 0)).trans
        ((le_maximum φ x).trans D.ball.maximum_bound)
    · rw [e,norm_zero]
      exact zero_le_one
  have small' : ‖(T u h).val 0‖ ≤ 1 := (le_maximum _ _).trans ((iso u h).trans_le small)
  refine ⟨⟨(T u h).val 0,small'⟩,Subtype.ext ?_⟩
  have val : (T u f).val 0 = (2:E) * (T u h).val 0 := by
    rw [← eq,map_add,← ref,Submodule.coe_add,Pi.add_apply,reflect_val,neg_zero,two_mul]
  have two : (2:R).val = (2:E) := by
    exact map_ofNat (algebraMap (R) E) 2
  change (T (u*v) φ).val 0 - (T u φ).val 0 * (r v).val = (2:R).val * (T u h).val 0
  rw [two,← val,map_mul,LinearEquiv.mul_apply,mul_comm]
  simp only [f,map_sub,map_smul,Submodule.coe_sub,Pi.sub_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]

end
end ACSP.Sp.Parameter
