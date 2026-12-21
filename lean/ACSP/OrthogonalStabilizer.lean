import ACSP.PairedCorrection
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Reduction to a pointwise stabilizer over any characteristic-zero field -/
namespace ACSP.Cayley.Orthogonal
open Module
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) (sym : ∀ x y, B x y = B y x)
    (W : Submodule F V)
    (rep : ∀ v, B v v ≠ 0 → ∃ w, B w w = B v v ∧ ∀ y ∈ W, B w y = 0)
    (P : Module.End F V → Prop)
    (step : ∀ g v w, B v v ≠ 0 → B w w = B v v →
      P ((reflect B w).comp ((reflect B v).comp g)) → P g)

variable [CharZero F] [FiniteDimensional F V]

include sym rep step in
theorem fix_nondegenerate
    (regular : ∀ x ∈ W, (∀ y ∈ W, B x y = 0) → x = 0)
    (base : ∀ g, W ≤ fixed g → P g)
    (g : Module.End F V) (iso : ∀ x y, B (g x) (g y) = B x y) : P g := by
  classical
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let D := B.domRestrict₁₂ W W
  have ds : LinearMap.BilinForm.IsSymm D := ⟨fun x y => sym x.val y.val⟩
  obtain ⟨e,orth⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp ds)
  have nz (i) : B (e i).val (e i).val ≠ 0 := by
    intro h
    have zero : D (e i) = 0 := by
      apply e.ext
      intro j
      by_cases n : i = j
      · subst j
        exact h
      exact orth n
    exact e.ne_zero i (Subtype.ext (regular _ (e i).property fun y hy =>
      LinearMap.congr_fun zero ⟨y,hy⟩))
  have move (s : Finset (Fin (finrank F W))) :
      ∃ h : Module.End F V, (∀ y z, B (h y) (h z) = B y z) ∧
        (∀ i ∈ s, h (e i).val = (e i).val) ∧ (P h → P g) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨g,iso,by simp,id⟩
    | @insert i s hi ih =>
      obtain ⟨h,ok,fix,back⟩ := ih
      obtain ⟨k,kok,kf,keep,kback⟩ := fix_vector B sym W rep P step h ok _ (e i).property (nz i)
      refine ⟨k,kok,?_,back ∘ kback⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact kf
      exact keep _ (e j).property (fix _ mem) (orth (fun eq => hi (eq.symm ▸ mem)))
  obtain ⟨h,_,fix,back⟩ := move Finset.univ
  have eq : h.comp W.subtype = W.subtype := e.ext fun i => fix i (Finset.mem_univ i)
  exact back (base h fun x hx => mem_fixed.mpr (LinearMap.congr_fun eq ⟨x,hx⟩))

end
end ACSP.Cayley.Orthogonal
