import ACSP.DihedralShearImage
import ACSP.BorelShears
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! # A continuous additive family of shears over the prime field completion -/
namespace ACSP.Sp.RankOne
open Matrix Module
open scoped Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

variable {p : ℕ} [Fact p.Prime] {L : Type} [Fintype L] [DecidableEq L]
    {ρ : GroupSp I ℚ_[p] →* GroupSp L ℚ_[p]}
    (hr : PreservesRelations ρ) (ct : Continuous ρ) (i : I)

theorem padic_scalar (f : ℚ_[p] →+ ℚ_[p]) (c : Continuous f) (z : ℚ_[p]) :
    f z = z * f 1 := by
  have e : ⇑f = fun x => x * f 1 := by
    apply (Padic.denseRange_ratCast p).equalizer c (continuous_id.mul continuous_const)
    funext q
    change f q = (q : ℚ_[p]) * f 1
    have eq := map_rat_smul f q (1 : ℚ_[p])
    simpa only [Rat.smul_def,mul_one] using eq
  exact congrFun e z

include hr ct in
theorem PreservesRelations.family :
    ∃ (u : Vec L ℚ_[p]) (a : ℚ_[p]), u ≠ 0 ∧ a ≠ 0 ∧
      ∀ t, ρ (x i t) = transv u (t*a) := by
  obtain ⟨u,a,nu,na,e⟩ := hr.shear i
  refine ⟨u,a,nu,na,fun t => act_ext fun z => ?_⟩
  have cx : Continuous (x i : ℚ_[p] → GroupSp I ℚ_[p]) := by
    apply upperShear_continuous.comp
    exact Continuous.subtype_mk (continuous_id.smul continuous_const) _
  funext j
  let f : ℚ_[p] →+ ℚ_[p] := AddMonoidHom.mk' (fun b => act (ρ (x i b)) z j - z j) (by
    intro s t
    have r := hr.sum _ _ _ _ (shear_sum i s t)
    rw [map_one] at r
    have h := (matrix_sum_iff _ _ _ _).mp r z
    rw [act_one] at h
    have v := congrFun h j
    rw [Pi.add_apply,Pi.add_apply] at v
    rw [show act (ρ (x i (s+t))) z j = _ from eq_sub_of_add_eq' v.symm]
    abel)
  have cf : Continuous f :=
    ((continuous_apply j).comp ((continuous_subtype_val.comp (ct.comp cx)).matrix_mulVec
      (continuous_const (y := z)))).sub continuous_const
  have k : act (ρ (x i t)) z j - z j = t * (act (ρ (x i 1)) z j - z j) :=
    padic_scalar f cf t
  rw [e,transv_act,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at k
  rw [transv_act,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination k

end
end ACSP.Sp.RankOne
