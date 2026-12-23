import ACSP.DihedralShearLine

/-! # The parameter of a symplectic transvection from its displacement line -/
namespace ACSP.Sp.RankOne
open Matrix Module
open scoped Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

theorem shear_parameter (g : GroupSp I K) (ng : g ≠ 1)
    {u : Vec I K} (nz : u ≠ 0) (line : ∀ z, ∃ a : K, a • u = act g z - z) :
    ∃ t : K, t ≠ 0 ∧ g = transv u t := by
  obtain ⟨v,hv⟩ := nonorthogonal nz
  have ne : form u v ≠ 0 := by rw [skew]; exact neg_ne_zero.mpr hv
  obtain ⟨c,hc⟩ := line v
  have e : g = transv u (c / form u v) := by
    apply act_ext
    intro z
    obtain ⟨a,ha⟩ := line z
    have s := preserved g z v
    rw [← sub_add_cancel (act g z) z,← sub_add_cancel (act g v) v,← ha,← hc,
      form_add,form_smul,form_add_r,form_smul_r,alt,form_add_r,form_smul_r,skew z u] at s
    have eq : a = c / form u v * form u z := by
      field_simp
      linear_combination s
    rw [transv_act,← eq,ha,add_comm,sub_add_cancel]
  refine ⟨_,?_,e⟩
  intro hz
  rw [hz] at e
  apply ng
  rw [e]
  apply act_ext
  intro z
  rw [transv_act,act_one,zero_mul,zero_smul,add_zero]

end
end ACSP.Sp.RankOne
