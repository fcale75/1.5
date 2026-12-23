import ACSP.DepthExact
import ACSP.SymplecticLevel

/-! # Principal symplectic subgroups over an open bounded valuation ring -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
open Topology
variable (int : Integral O) (mem : t ∈ O) (nz : t ≠ 0)

include mem in
theorem integral_of_principal {g : GroupSp I P} (h : Principal O t g) :
    g ∈ matrices O I := by
  intro i j
  obtain ⟨b,hb,e⟩ := h i j
  rw [Matrix.sub_apply,sub_eq_iff_eq_add] at e
  rw [e]
  exact O.add_mem (O.mul_mem mem hb) (by simp [one_apply]; split <;> simp)

theorem multiply_difference {g h : GroupSp I P} (a : g ∈ matrices O I)
    (b : Principal O t h) (i j : I ⊕ I) :
    ∃ z ∈ O, (g.val * (h.val - 1)) i j = t*z := by
  choose z hz eq using b
  refine ⟨∑ l, g.val i l * z l j,O.sum_mem (fun l _ => O.mul_mem (a i l) (hz l j)),?_⟩
  rw [Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by rw [eq,mul_left_comm])

def subgroup (I : Type) [Fintype I] [DecidableEq I] (int : Integral O)
    (mem : t ∈ O) (nz : t ≠ 0) : OpenSubgroup (GroupSp I P) where
  carrier := {g | Principal O t g}
  one_mem' := fun _ _ => ⟨0,O.zero_mem,by simp⟩
  mul_mem' := by
    intro g h a b i j
    obtain ⟨z,hz,e⟩ := multiply_difference (integral_of_principal mem a) b i j
    obtain ⟨w,hw,d⟩ := a i j
    refine ⟨z+w,O.add_mem hz hw,?_⟩
    rw [mul_add,← e,← d,← Matrix.add_apply,Matrix.mul_sub,Matrix.mul_one]
    change (g.val*h.val - 1) i j = _
    rw [sub_add_sub_cancel]
  inv_mem' := by
    intro g a i j
    obtain ⟨z,hz,e⟩ := multiply_difference
      ((matrices O I).inv_mem (integral_of_principal mem a)) a i j
    refine ⟨-z,O.neg_mem hz,?_⟩
    have eq : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [mul_neg,← e,Matrix.mul_sub,Matrix.mul_one,eq,← Matrix.neg_apply,neg_sub]
  isOpen' := by
    have eq : {g : GroupSp I P | Principal O t g} =
        {g | ∀ i j, (g.val - 1) i j / t ∈ O} := by
      ext g
      simp only [Set.mem_ofPred_eq,Principal]
      refine forall_congr' fun i => forall_congr' fun j => ?_
      constructor
      · rintro ⟨z,hz,e⟩
        rwa [e,mul_div_cancel_left₀ _ nz]
      exact fun h => ⟨_,h,(mul_div_cancel₀ _ nz).symm⟩
    rw [eq]
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      int.isOpen.preimage (((continuous_subtype_val.sub continuous_const).matrix_elem i j).div_const t)

include int mem nz in
theorem subgroup_compact [ProperSpace P] (I : Type) [Fintype I] [DecidableEq I]
    [IsTopologicalGroup (GroupSp I P)] : CompactSpace (subgroup I int mem nz) :=
  isCompact_iff_compactSpace.mp ((integralLevel_compact (I := I) O int.isOpen int.compact).of_isClosed_subset (subgroup I int mem nz).isClosed (fun _ => integral_of_principal mem))

end
end ACSP.Sp.Parameter.Depth
