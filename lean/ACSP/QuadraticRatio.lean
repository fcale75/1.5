import ACSP.UnboundedLines

/-!
# The character over the quadratic field

On the subgroup fixing the two lines take the ratio of the diagonal
entries. Conjugation by an interchange inverts this character. At a
split place it is trivial as soon as the local traces vanish.
-/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
variable {G W k : Type} [Group G] [Group W] [Field k] [TopologicalSpace G]
    {ρ : G →* GL (Fin 2) k} {ε : Quadratic G} {B : GL (Fin 2) k}

namespace Sign
variable (s : Sign ρ ε)

def axis (i : Fin 2) : ε.ker →* k where
  toFun g := (ρ g.val).val i i
  map_one' := by rw [Subgroup.coe_one,map_one,Units.val_one,Matrix.one_apply_eq]
  map_mul' g h := by
    have hg := (s.diag _).mp (MonoidHom.mem_ker.mp g.property)
    rw [Subgroup.coe_mul,map_mul,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> simp [hg.1,hg.2]

def ratio : ε.ker →* kˣ := (s.axis 0).toHomUnits / (s.axis 1).toHomUnits

theorem ratio_val (g : ε.ker) :
    (s.ratio g).val = (ρ g.val).val 0 0 / (ρ g.val).val 1 1 := by
  rw [ratio,MonoidHom.div_apply,Units.val_div_eq_div_val]
  rfl

theorem ratio_lc (lc : IsLocallyConstant ρ) : IsLocallyConstant s.ratio := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (lc.comp_continuous continuous_subtype_val) x] with y eq
  change ρ y.val = ρ x.val at eq
  apply Units.ext
  rw [s.ratio_val,s.ratio_val,eq]

theorem inverted {g : G} (h : ε g ≠ 1) (x : ε.ker) :
    s.ratio (MulAut.conjNormal g x) = (s.ratio x)⁻¹ := by
  let y : ε.ker := MulAut.conjNormal g x
  have eq : ρ y.val * ρ g = ρ g * ρ x.val := by
    change ρ (g*x.val*g⁻¹) * ρ g = _
    rw [← map_mul,inv_mul_cancel_right,map_mul]
  have zero := (s.anti g).mp h
  have ne := GeneralLinearGroup.det_ne_zero (ρ g)
  rw [det_fin_two,zero.1,zero_mul,zero_sub,neg_ne_zero] at ne
  have first : (ρ y.val).val 0 0 = (ρ x.val).val 1 1 := by
    apply mul_right_cancel₀ (left_ne_zero_of_mul ne)
    have e := congrArg (fun M : GL (Fin 2) k => M.val 0 1) eq
    simpa only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,zero.1,zero.2,
      mul_zero,zero_mul,add_zero,zero_add,mul_comm ((ρ g).val 0 1)] using e
  have second : (ρ y.val).val 1 1 = (ρ x.val).val 0 0 := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul ne)
    have e := congrArg (fun M : GL (Fin 2) k => M.val 1 0) eq
    simpa only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,zero.1,zero.2,
      mul_zero,zero_mul,add_zero,zero_add,mul_comm ((ρ g).val 1 0)] using e
  change s.ratio y = _
  apply Units.ext
  rw [s.ratio_val,Units.val_inv_eq_inv_val,s.ratio_val,first,second,inv_div]

theorem trivial_on_kernel (g : ε.ker) (h : ρ g.val = 1) : s.ratio g = 1 := by
  apply Units.ext
  rw [s.ratio_val,h,Units.val_one,Matrix.one_apply_eq,Matrix.one_apply_eq,div_one,Units.val_one]

theorem trivial_on_trace [CharP k 2] (g : ε.ker) (h : (ρ g.val).val.trace = 0) :
    s.ratio g = 1 := by
  rw [trace_fin_two,CharTwo.add_eq_zero] at h
  have ne : (ρ g.val).val 1 1 ≠ 0 := ((s.axis 1).toHomUnits g).ne_zero
  apply Units.ext
  rw [s.ratio_val,h,div_self ne,Units.val_one]

end Sign
end
end ACSP.TwoLines
