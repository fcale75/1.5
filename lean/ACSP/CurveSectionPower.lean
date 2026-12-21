import ACSP.CurveSectionRigidity

/-! # The tensor power commutes with translation up to a scalar

Conjugate the power map by the two translation lifts. The resulting
map still takes 1 to a section without affine zeros, hence to a
constant. Apply it to sections agreeing with a constant at one point
to determine its values away from the translating point.
-/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {n r : ℕ}

theorem homogeneous (z : Space k n) (r : ℕ) (c : k) :
    power (c • z) r = c^r • power z r := by
  apply determined ∅
  intro x _ y h
  rw [read_power _ _ h,read_scale,read_scale,read_power _ _ h,mul_pow]

omit [IsAlgClosed k] [CharP k 2] in
theorem Moves.back {u : Points k} {f : Space k n ≃ₗ[k] Space k n}
    (a : Moves u f) (z : Space k n) (P : Points k) :
    vanishes (f.symm z) P ↔ vanishes z (P-u) := by
  have h := a (f.symm z) (P-u)
  rw [f.apply_symm_apply,sub_add_cancel] at h
  exact h.symm

omit [IsAlgClosed k] in
theorem power_difference (z w : Space k n) (a : k) (r : ℕ)
    {P : Points k} (nz : P ≠ 0) (h : vanishes (z-a • w) P) :
    vanishes (power z r - a^r • power w r) P := by
  cases P with
  | zero => exact (nz rfl).elim
  | some x y hx =>
    change read (z-a • w) x y = 0 at h
    rw [read_sub,read_scale,sub_eq_zero] at h
    change read (power z r - a^r • power w r) x y = 0
    rw [read_sub,read_scale,read_power _ _ hx,read_power _ _ hx,h,mul_pow,sub_self]

theorem tensor {u : Points k} {f : Space k n ≃ₗ[k] Space k n}
    {g : Space k (n*r) ≃ₗ[k] Space k (n*r)}
    (hf : Moves u f) (hg : Moves u g) (pos : 0 < r) :
    ∃ c : kˣ, ∀ z, power (f z) r = c.val • g (power z r) := by
  let F := fun z => g.symm (power (f z) r)
  have same (z : Space k n) (P : Points k) : vanishes (F z) P ↔ vanishes z P := by
    unfold F
    rw [hg.back,vanishes_power _ pos,hf,sub_add_cancel]
  obtain ⟨c,hc⟩ := affine_unit (z := F (one k n)) (by
    intro x y h e
    have zero : read (one k n) x y = 0 := (same _ (.some x y h)).mp e
    exact one_ne_zero ((read_one _ _).symm.trans zero))
  refine ⟨c,fun z => ?_⟩
  suffices F z = c.val • power z r by
    simpa [F] using congrArg g this
  apply determined {Abscissa.num u}
  intro x out y h
  let P := Affine.Point.some x y h
  have nz : P-u ≠ 0 := by
    intro e
    apply out
    exact Finset.mem_singleton.mpr (congrArg Abscissa.num (sub_eq_zero.mp e))
  let a := read z x y
  have d : vanishes (z-a • one k n) P := by
    change read (z-a • one k n) x y = 0
    rw [read_sub,read_scale,read_one,mul_one,sub_self]
  have df : vanishes (f z - a • f (one k n)) (P-u) := by
    rw [← map_smul,← map_sub,hf,sub_add_cancel]
    exact d
  have e : vanishes (F z - a^r • F (one k n)) P := by
    unfold F
    rw [← map_smul,← map_sub,hg.back]
    exact power_difference _ _ _ _ nz df
  change read (F z - a^r • F (one k n)) x y = 0 at e
  rw [hc,read_sub,read_scale,read_scale,read_one,mul_one,sub_eq_zero] at e
  rw [e,read_scale,read_power _ _ h,mul_comm]

end
end ACSP.Inversion.HamiltonCurve.Pole
