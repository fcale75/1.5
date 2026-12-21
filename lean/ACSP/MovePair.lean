import ACSP.TransvectionAction

/-! # Moving a symplectic pair by transvections -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
local notation "V" => Vec I K
local notation "H" => GroupSp I K

theorem nonorthogonal {v : V} (nv : v ≠ 0) : ∃ u, form u v ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nv
  exact ⟨_,by rw [partner j v]; exact hj⟩

theorem move_vector {v w : V} (nv : v ≠ 0) (nw : w ≠ 0) :
    ∃ g : H, act g v = w := by
  obtain ⟨u,hu⟩ := nonorthogonal nv
  obtain ⟨t,ht⟩ := nonorthogonal nw
  have h : ∃ b, form b v ≠ 0 ∧ form b w ≠ 0 := by
    by_cases a : form u w = 0
    · by_cases b : form t v = 0
      · exact ⟨u+t,by rw [form_add,b,add_zero]; exact hu,by rw [form_add,a,zero_add]; exact ht⟩
      exact ⟨t,b,ht⟩
    exact ⟨u,hu,a⟩
  obtain ⟨b,hv,hw⟩ := h
  have e : form w b ≠ 0 := by rw [skew]; exact neg_ne_zero.mpr hw
  exact ⟨transv (w-b) (form w b)⁻¹ * transv (b-v) (form b v)⁻¹,
    by rw [act_mul,transv_step v b hv,transv_step b w e]⟩

/-- Transvections fixing v act transitively on partners of fixed nonzero pairing. -/
theorem move_partner {v a b : V} (h : form a v = form b v) (nz : form b v ≠ 0)
    (L : Subgroup (H)) (mem : ∀ z, form z v = 0 → ∀ t, transv z t ∈ L) :
    ∃ g ∈ L, act g v = v ∧ act g a = b := by
  have step (x y : V) (eq : form x v = form y v) (ne : form y x ≠ 0) :
      ∃ g ∈ L, act g v = v ∧ act g x = y := by
    have orth : form (y-x) v = 0 := by rw [form_sub,eq,sub_self]
    exact ⟨_,mem (y-x) orth _,transv_fix _ orth,transv_step x y ne⟩
  by_cases e : form b a = 0
  · have d : form (a+v) v = form b v := by rw [form_add,alt,add_zero,h]
    obtain ⟨g,hg,gv,ga⟩ := step a (a+v) (h.trans d.symm) (by
      rw [form_add,alt,zero_add,skew,h]; exact neg_ne_zero.mpr nz)
    obtain ⟨l,hl,lv,la⟩ := step (a+v) b d (by rw [form_add_r,e,zero_add]; exact nz)
    exact ⟨l*g,L.mul_mem hl hg,by rw [act_mul,gv,lv],by rw [act_mul,ga,la]⟩
  exact step a b h e

theorem move_pair {v w a b : V} (h : form w v = form b a) (nz : form b a ≠ 0) :
    ∃ g : H, act g v = a ∧ act g w = b := by
  have nv : v ≠ 0 := fun e => nz (by rw [← h,e,form_zero_r])
  have na : a ≠ 0 := fun e => nz (by rw [e,form_zero_r])
  obtain ⟨g,hg⟩ := move_vector nv na
  have e : form (act g w) a = form b a := by rw [← hg,preserved,h,hg]
  obtain ⟨l,_,hl,hw⟩ := move_partner e nz ⊤ (fun _ _ _ => Subgroup.mem_top _)
  exact ⟨l*g,by rw [act_mul,hg,hl],by rw [act_mul,hw]⟩

theorem alternative_partner {v z : V} (nv : v ≠ 0) :
    (∃ a : K, z = a • v) ∨ ∃ w : V, form w v ≠ 0 ∧ form w z = 0 := by
  obtain ⟨u,hu⟩ := nonorthogonal nv
  by_cases h : form u z = 0
  · exact Or.inr ⟨u,hu,h⟩
  by_cases e : z = (form u z / form u v) • v
  · exact Or.inl ⟨_,e⟩
  obtain ⟨b,hb⟩ := nonorthogonal (sub_ne_zero.mpr e)
  rw [form_sub_r,form_smul_r] at hb
  right
  refine ⟨b - (form b z / form u z) • u,?_,?_⟩
  · rw [form_sub,form_smul]
    intro f
    apply hb
    field_simp at f ⊢
    linear_combination -f
  rw [form_sub,form_smul,div_mul_cancel₀ _ h,sub_self]

end RankOne

end
end ACSP.Sp

