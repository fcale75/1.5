import ACSP.PlaneCriterion

/-! # The two Bruhat cells for the lifted plane -/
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

def planeGroup : Subgroup (M) :=
  Subgroup.closure (Set.range (X i c) ∪ Set.range (W i c))

theorem x_mem (t : K) : X i c t ∈ planeGroup i c :=
  Subgroup.subset_closure (Or.inl ⟨t,rfl⟩)

theorem w_mem (a : Kˣ) : W i c a ∈ planeGroup i c :=
  Subgroup.subset_closure (Or.inr ⟨a,rfl⟩)

theorem y_mem (t : K) : Y i c t ∈ planeGroup i c := by
  have eq := weyl_one_x i c (-t)
  rw [neg_neg] at eq
  rw [← eq]
  exact (planeGroup i c).mul_mem ((planeGroup i c).mul_mem (w_mem i c 1)
    (x_mem i c _)) ((planeGroup i c).inv_mem (w_mem i c 1))

theorem x_zero : X i c 0 = 1 :=
  mul_left_cancel (a := X i c 0) (by rw [← x_add,add_zero,mul_one])

def Bruhat (g : M) : Prop :=
  (∃ (a : Kˣ) (t : K), g = T i c a * X i c t) ∨
    ∃ (s : K) (a : Kˣ) (t : K), g = X i c s * W i c a * X i c t

variable (tor : ∀ a b, T i c a * T i c b = T i c (a*b))

include tor
theorem torus_inv (a : Kˣ) : (T i c a)⁻¹ = T i c a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [tor,mul_inv_cancel,t_one]

theorem left_torus_w (a b : Kˣ) : T i c a * W i c b = W i c (a*b) := by
  rw [weyl_torus i c b,← mul_assoc,tor,← weyl_torus]

theorem right_torus_w (a b : Kˣ) : W i c a * T i c b = W i c (a*b⁻¹) := by
  rw [weyl_torus i c a,mul_assoc,mul_inv_eq_iff_eq_mul.mp (weyl_one_t i c b),
    ← mul_assoc,tor,← weyl_torus]

theorem two_w (a b : Kˣ) : W i c a * W i c b = T i c (a*(-b)⁻¹) := by
  rw [← tor,← torus_inv i c tor,torus_ratio,w_inv,inv_inv]

theorem bruhat_x {g : M} (hg : Bruhat i c g) (u : K) : Bruhat i c (X i c u * g) := by
  rcases hg with ⟨a,t,rfl⟩ | ⟨s,a,t,rfl⟩
  · left
    refine ⟨a,(a⁻¹).val^2*u+t,?_⟩
    have e := torus_x i c a⁻¹ u
    rw [← torus_inv i c tor,inv_inv] at e
    rw [x_add,← e]
    group
  right
  exact ⟨u+s,a,t,by rw [x_add,mul_assoc,mul_assoc,mul_assoc]⟩

theorem bruhat_w {g : M} (hg : Bruhat i c g) (u : Kˣ) : Bruhat i c (W i c u * g) := by
  rcases hg with ⟨a,t,rfl⟩ | ⟨s,a,t,rfl⟩
  · right
    exact ⟨0,u*a⁻¹,t,by rw [x_zero,one_mul,← mul_assoc,right_torus_w i c tor]⟩
  by_cases hs : s = 0
  · subst s
    left
    exact ⟨u*(-a)⁻¹,t,by rw [x_zero,one_mul,← mul_assoc,two_w i c tor]⟩
  let b := Units.mk0 s hs
  have f := mul_inv_eq_iff_eq_mul.mp (weyl_y i c u b.inv)
  have e := mul_inv_eq_iff_eq_mul.mp (weyl_y i c (-a) b.inv)
  rw [w_inv] at e
  have r : Y i c b.inv * W i c a = W i c a * X i c (-((-a).val^2*b.inv)) := by
    rw [← inv_mul_eq_iff_eq_mul]
    rw [← mul_assoc,e,inv_mul_cancel_right]
  right
  refine ⟨-(u.val^2*b.inv), (u*(-b)⁻¹)*a, -((-a).val^2*b.inv)+t,?_⟩
  change W i c u * (X i c b.val * W i c a * X i c t) = _
  rw [through_weyl i c b,mul_assoc (Y i c b.inv * W i c b) _ (W i c a),r,
    ← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,f,x_add,← left_torus_w i c tor,← two_w i c tor]
  simp only [mul_assoc]

theorem bruhat {g : M} (hg : g ∈ planeGroup i c) : Bruhat i c g := by
  unfold planeGroup at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact Or.inl ⟨1,0,by rw [t_one,x_zero,one_mul]⟩
  | mul_left x hx y _ h =>
    rcases hx with ⟨t,rfl⟩ | ⟨a,rfl⟩
    · exact bruhat_x i c tor h t
    exact bruhat_w i c tor h a
  | inv_mul_cancel x hx y _ h =>
    rcases hx with ⟨t,rfl⟩ | ⟨a,rfl⟩
    · rw [← x_inv]; exact bruhat_x i c tor h _
    rw [← w_inv]; exact bruhat_w i c tor h _

end RankOne

end
end ACSP.Sp

