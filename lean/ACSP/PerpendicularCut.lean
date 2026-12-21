import ACSP.RadicalFaithful

/-! # Cutting by a hyperplane and projecting off a symplectic plane -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
local notation "V" => Vec I K
local notation "H" => GroupSp I K

local notation "B" => Submodule K (Vec I K)

def cut (U : B) (w : V) : B where
  carrier := {z | z ∈ U ∧ form w z = 0}
  zero_mem' := ⟨U.zero_mem,form_zero_r _⟩
  add_mem' := fun {x y} hx hy => ⟨U.add_mem hx.1 hy.1,by
    rw [form_add_r,hx.2,hy.2,zero_add]⟩
  smul_mem' := fun a x hx => ⟨U.smul_mem a hx.1,by rw [form_smul_r,hx.2,mul_zero]⟩

theorem cut_lt {U : B} {w v : V} (hv : v ∈ U) (nz : form w v ≠ 0) :
    cut U w < U := by
  refine lt_of_le_not_ge (fun _ h => h.1) ?_
  exact fun le => nz (le hv).2

theorem cut_cover {U : B} {w r : V} (hr : r ∈ U) (nw : form w r ≠ 0)
    (v : V) (hv : v ∈ U) :
    ∃ (s : K) (b : V), b ∈ cut U w ∧ v = s • r + b := by
  let s := form w v / form w r
  exact ⟨s,v-s • r,⟨U.sub_mem hv (U.smul_mem _ hr),by
    rw [form_sub_r,form_smul_r,show s * form w r = form w v from div_mul_cancel₀ _ nw,sub_self]⟩,
    (add_sub_cancel _ _).symm⟩

omit [Fintype I] [DecidableEq I] in
theorem pair_le {U : B} {v w : V} (hv : v ∈ U) (hw : w ∈ U) : pairSpace v w ≤ U := by
  rintro _ ⟨a,b,rfl⟩
  exact U.add_mem (U.smul_mem a hv) (U.smul_mem b hw)

theorem perpendicular_part {v w : V} (nz : form w v ≠ 0) (z : V) :
    ∃ r : V, z-r ∈ pairSpace v w ∧ ∀ b ∈ pairSpace v w, form r b = 0 := by
  let a := form z w / form v w
  let b := form z v / form w v
  let r := z - (a • v + b • w)
  have ne : form v w ≠ 0 := by rw [skew]; exact neg_ne_zero.mpr nz
  have x : form r v = 0 := by
    unfold r b
    rw [form_sub,form_add,form_smul,form_smul,alt,mul_zero,zero_add,div_mul_cancel₀ _ nz,sub_self]
  have y : form r w = 0 := by
    unfold r a
    rw [form_sub,form_add,form_smul,form_smul,alt,mul_zero,add_zero,div_mul_cancel₀ _ ne,sub_self]
  refine ⟨r,⟨a,b,sub_sub_cancel z _⟩,?_⟩
  rintro _ ⟨s,t,rfl⟩
  rw [form_add_r,form_smul_r,form_smul_r,x,y,mul_zero,mul_zero,add_zero]

theorem perpendicular_partner {v w r : V} (nz : form w v ≠ 0)
    (hr : ∀ b ∈ pairSpace v w, form r b = 0) (nr : r ≠ 0) :
    ∃ d, form d r ≠ 0 ∧ ∀ b ∈ pairSpace v w, form d b = 0 := by
  obtain ⟨z,ne⟩ := nonorthogonal nr
  obtain ⟨d,hd,e⟩ := perpendicular_part nz z
  have h : form (z-d) r = 0 := by rw [skew,hr _ hd,neg_zero]
  rw [form_sub,sub_eq_zero] at h
  exact ⟨d,h ▸ ne,e⟩

omit [Fintype I] [DecidableEq I] in
theorem line_cover {r : V} {U : B} (z : V) (h : z ∈ Submodule.span K {r} ⊔ U) :
    ∃ (s : K) (b : V), b ∈ U ∧ z = s • r + b := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp ha
  exact ⟨s,b,hb,rfl⟩

end RankOne

end
end ACSP.Sp

