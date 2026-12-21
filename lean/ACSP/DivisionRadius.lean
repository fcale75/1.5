import ACSP.DivisionConstituent

/-! # Depth zero for an irreducible representation of a division algebra

A vector fixed by a ball around one has all its translates fixed by
the same ball. Hence for an irreducible constituent the vectors in
the definition of depth zero may vary with the radius.
-/
namespace ACSP.ClassSet
open Weil
noncomputable section
variable {D Y K : Type} [NormedDivisionRing D] [Field K] [AddCommGroup Y] [Module K Y]
    (π : Dˣ →* Y ≃ₗ[K] Y) (W : Submodule K Y) (η : Dˣ →* Kˣ)

/-- Positive depths correspond to radii strictly between zero and one. -/
def DivisionDepthZero : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ y ∈ W, y ≠ 0 ∧
    ∀ d : Dˣ, ‖d.val - 1‖ < a → (η d).val • π d y = y

def fixedBall (a : ℝ) : Submodule K Y where
  carrier := {y | y ∈ W ∧ ∀ d : Dˣ, ‖d.val - 1‖ < a → (η d).val • π d y = y}
  zero_mem' := ⟨W.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    refine ⟨W.add_mem hx hy,fun d hd => ?_⟩
    rw [map_add,smul_add,fx d hd,fy d hd]
  smul_mem' := by
    rintro c x ⟨hx,fx⟩
    refine ⟨W.smul_mem c hx,fun d hd => ?_⟩
    rw [map_smul,smul_comm,fx d hd]

theorem fixedBall_stable (stable : Stable π W) (a : ℝ) : Stable π (fixedBall π W η a) := by
  rintro g y ⟨hy,fix⟩
  refine ⟨stable g y hy,fun d hd => ?_⟩
  have small : ‖(g⁻¹*d*g).val - 1‖ < a := by
    have e : (g⁻¹*d*g).val - 1 = g.val⁻¹ * (d.val - 1) * g.val := by
      rw [Units.val_mul,Units.val_mul,Units.val_inv_eq_inv_val,mul_sub,sub_mul,
          mul_one,inv_mul_cancel₀ g.ne_zero]
    rw [e,norm_mul,norm_mul,norm_inv,mul_comm _ ‖g.val‖,← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr g.ne_zero),one_mul]
    exact hd
  have h := congrArg (π g) (fix _ small)
  rw [map_smul,← LinearEquiv.mul_apply,← map_mul,← mul_assoc,mul_inv_cancel_left,
    map_mul η,map_mul η,map_inv,mul_comm _ (η g),← mul_assoc,mul_inv_cancel,one_mul,
    map_mul π,LinearEquiv.mul_apply] at h
  exact h

variable {π W η}
theorem DivisionDepthZero.fixed (h : DivisionDepthZero π W η) (stable : Stable π W)
    (irr : ∀ U ≤ W, Stable π U → U ≠ ⊥ → U = W) {y : Y} (hy : y ∈ W)
    {d : Dˣ} (hd : d ∈ principalUnits D) : (η d).val • π d y = y := by
  obtain ⟨a,ha,lt⟩ := exists_between (show ‖d.val - 1‖ < 1 from hd)
  obtain ⟨x,hx,nz,fix⟩ := h a ((norm_nonneg _).trans_lt ha) lt
  have eq := irr (fixedBall π W η a) (fun _ hm => hm.1) (fixedBall_stable π W η stable a)
    ((Submodule.ne_bot_iff _).mpr ⟨x,⟨hx,fix⟩,nz⟩)
  have mem : y ∈ fixedBall π W η a := eq.symm ▸ hy
  exact mem.2 d ha

end
end ACSP.ClassSet
