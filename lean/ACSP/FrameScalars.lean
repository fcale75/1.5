import ACSP.FrameMultiplication
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Ambiguity of a lift to a line bundle

It suffices to have a single nonzero, finite dimensional space of sections.
Multiplication by a regular function has an eigensection. The eigenvalue
determines the function on a nonempty open set, hence everywhere. -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] {R : LocalFunctions k X}
    {F G N : Frame k X} {c d : X → kˣ} [IsAlgClosed k]

theorem regular_constant [FiniteDimensional k (R.sections N)]
    (s : R.sections N) (nz : ∃ x, s.val x ≠ 0)
    (f : X → k) (reg : ∀ x, f ∈ R.ring x) : ∃ a, ∀ x, f x = a := by
  let _ := R.top
  let _ := R.irr
  obtain ⟨x,hx⟩ := nz
  let _ : Nontrivial (R.sections N) :=
    ⟨s,0,fun e => hx (congrArg (fun t : R.sections N => t.val x) e)⟩
  let m : Module.End k (R.sections N) :=
    { toFun := fun t => ⟨f * t.val,by
        intro y
        convert (R.ring y).mul_mem (reg y) (t.property y) using 1
        ext z
        exact mul_left_comm _ _ _⟩
      map_add' := fun t u => Subtype.ext (mul_add f t.val u.val)
      map_smul' := fun a t => Subtype.ext (funext (fun z => mul_left_comm (f z) a (t.val z))) }
  obtain ⟨a,ha⟩ := m.exists_eigenvalue
  obtain ⟨u,hu⟩ := ha.exists_hasEigenvector
  have ne : {z | u.val z ≠ 0}.Nonempty := by
    by_contra h
    exact hu.2 (Subtype.ext (funext (fun z => Classical.byContradiction (fun hz => h ⟨z,hz⟩))))
  have op : IsOpen {z | f z ≠ a} := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have mem := (R.ring y).sub_mem (reg y) ((R.ring y).algebraMap_mem a)
    have e := R.nonzero y _ mem (sub_ne_zero.mpr (show f y ≠ a from hy))
    simpa only [Pi.sub_apply,Algebra.algebraMap_eq_smul_one,Pi.smul_apply,
      Pi.one_apply,smul_eq_mul,mul_one,sub_ne_zero] using e
  refine ⟨a,fun y => ?_⟩
  by_contra h
  obtain ⟨z,hz,hn⟩ := nonempty_preirreducible_inter (R.open_nonzero u) op ne ⟨y,h⟩
  have e : f z * u.val z = a * u.val z :=
    congrArg (fun v : R.sections N => v.val z) hu.apply_eq_smul
  exact hn (mul_right_cancel₀ hz e)

theorem RegularChange.proportional [FiniteDimensional k (R.sections N)]
    (s : R.sections N) (nz : ∃ x, s.val x ≠ 0)
    (h : R.RegularChange F G c) (g : R.RegularChange F G d) :
    ∃ a : kˣ, ∀ y, d y = a * c y := by
  have reg (x : X) : (fun y => ((d * c⁻¹) y).val) ∈ R.ring x := by
    convert h.inverse.compose g x using 1
    ext y
    rw [mul_comm (G x y),mul_div_cancel_right]
  obtain ⟨a,ha⟩ := regular_constant s nz _ reg
  refine ⟨(d * c⁻¹) 0,fun y => ?_⟩
  have eq : (d * c⁻¹) 0 = (d * c⁻¹) y := Units.ext ((ha 0).trans (ha y).symm)
  rw [eq,Pi.mul_apply,Pi.inv_apply,inv_mul_cancel_right]

theorem translate_proportional [FiniteDimensional k (R.sections N)]
    (s : R.sections N) (nz : ∃ x, s.val x ≠ 0) {x : X}
    (h : R.RegularChange (move F x) F c) (g : R.RegularChange (move F x) F d) :
    ∃ a : kˣ, ∀ u, translateBy g u = a.val • translateBy h u := by
  obtain ⟨a,ha⟩ := RegularChange.proportional s nz h g
  refine ⟨a,fun u => Subtype.ext (funext (fun y => ?_))⟩
  change (d y).val * u.val (y+x) = a.val * ((c y).val * u.val (y+x))
  rw [ha,Units.val_mul,mul_assoc]

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
