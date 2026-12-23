import ACSP.HurwitzProductRestriction

/-!
# Vanishing in degree two on a product

Once the cocycle vanishes on the second factor, its commutation
defect along that factor is a one-cocycle. Remove it by changing
the lifts of the first factor, and multiply the two systems of lifts.
The only possible remaining errors are fixed by the second factor.
-/
namespace ACSP.Hurwitz.ProductCohomology
open Module
noncomputable section

variable {A B k V : Type} [Group A] [Group B] [Field k] [AddCommGroup V] [Module k V]
    (ρ : A × B →* V ≃ₗ[k] V)

variable {β : A × B → A × B → V}

theorem zero_axes (h : Two ρ β) (z : β 1 1 = 0) (x : A × B) :
    β 1 x = 0 ∧ β x 1 = 0 := by
  have a := h 1 1 x
  have b := h x 1 1
  simp only [one_mul,map_one,z,add_zero] at a
  simp only [mul_one,z,map_zero,add_zero] at b
  exact ⟨(add_left_cancel (a.symm.trans (add_zero _).symm)),
    add_left_cancel (b.trans (add_zero _).symm)⟩

theorem zero_mixed (fix : NoFixed (ρ.comp right)) (h : Two ρ β)
    (rr : ∀ b c, β (right b) (right c) = 0)
    (lr : ∀ a b, β (left a) (right b) = 0)
    (rl : ∀ b a, β (right b) (left a) = 0) :
    ∀ x y, β x y = 0 := by
  have ll (a t : A) : β (left a) (left t) = 0 := by
    apply fix
    intro b
    have u := defect_first ρ h (commute a b) (commute t b)
    rw [← map_mul] at u
    simp only [defect,lr,rl,sub_zero,map_zero,add_zero,eq_neg_iff_add_eq_zero,zero_add] at u
    exact sub_eq_zero.mp u
  have xr (x : A × B) (b : B) : β x (right b) = 0 := by
    obtain ⟨a,c⟩ := x
    have u := h (left a) (right c) (right b)
    rw [decompose,lr,← map_mul,lr,rr,map_zero,add_zero,add_zero] at u
    exact u
  have xl (x : A × B) (a : A) : β x (left a) = 0 := by
    obtain ⟨t,b⟩ := x
    have u := h (right b) (left t) (left a)
    rw [← commute,decompose,rl,← map_mul,rl,ll,map_zero,add_zero,add_zero] at u
    exact u
  rintro x ⟨a,b⟩
  have u := h x (left a) (right b)
  rw [decompose,lr,map_zero,xr,xl,add_zero,add_zero] at u
  exact u.symm

theorem split_mixed (fix : NoFixed (ρ.comp right)) (one : FirstZero (ρ.comp right))
    (h : Two ρ β) (rr : ∀ b c, β (right b) (right c) = 0) :
    ∃ d, ∀ x y, β x y = boundary ρ d x y := by
  have z : β 1 1 = 0 := by simpa only [map_one] using rr 1 1
  have is_one (a : A) : One (ρ.comp right) (fun b => defect β (left a) (right b)) := by
    intro b c
    have u := defect_second ρ h (commute a b) (commute a c)
    rw [rr,diff,map_zero,sub_zero,← map_mul,sub_eq_zero] at u
    exact u.symm
  choose f hf using fun a => one _ (is_one a)
  have f1 : f 1 = 0 := by
    apply fix
    intro b
    have u := hf 1 b
    rw [map_one,defect,(zero_axes ρ h z _).1,(zero_axes ρ h z _).2,sub_zero] at u
    exact sub_eq_zero.mp u.symm
  let d (x : A × B) := -f x.1 - β (left x.1) (right x.2)
  have dl (a : A) : d (left a) = -f a := by
    change -f a - β (left a) (right 1) = _
    rw [map_one,(zero_axes ρ h z _).2,sub_zero]
  have dr (b : B) : d (right b) = 0 := by
    change -f 1 - β (left 1) (right b) = _
    rw [f1,neg_zero,map_one,(zero_axes ρ h z _).1,sub_zero]
  have lr (a : A) (b : B) : boundary ρ d (left a) (right b) = β (left a) (right b) := by
    rw [boundary,dl,dr,map_zero,add_zero,decompose]
    change -f a - (-f a - β (left a) (right b)) = _
    abel
  refine ⟨d,fun x y => sub_eq_zero.mp (zero_mixed ρ fix (subtract ρ h d) ?_ ?_ ?_ x y)⟩
  · intro b c
    rw [rr,boundary,← map_mul,dr,dr,dr,map_zero,add_zero,sub_zero,sub_zero]
  · intro a b
    rw [lr,sub_self]
  intro b a
  have u := defect_boundary ρ d (commute a b)
  rw [dl,dr,diff,diff,map_zero,sub_zero,map_neg,defect,lr] at u
  have v := hf a b
  rw [defect,diff,MonoidHom.comp_apply] at v
  have e : β (left a) (right b) - boundary ρ d (right b) (left a) =
      β (left a) (right b) - β (right b) (left a) := by rw [u,v]; abel
  rw [sub_right_inj.mp e,sub_self]

theorem second_zero (q : Retraction ρ) (fix : NoFixed (ρ.comp right))
    (one : FirstZero (ρ.comp right)) : SecondZero ρ := by
  intro β h
  obtain ⟨f,hf⟩ := restrict_two ρ q h
  let d (x : A × B) := f x.2
  obtain ⟨g,hg⟩ := split_mixed ρ fix one (subtract ρ h d) (by
    intro b c
    rw [hf]
    exact sub_self _)
  refine ⟨fun x => g x + d x,?_⟩
  intro x y
  have e := sub_eq_iff_eq_add.mp (hg x y)
  rw [e]
  unfold boundary
  rw [map_add,sub_add_sub_comm,add_add_add_comm (g x)]

end
end ACSP.Hurwitz.ProductCohomology
