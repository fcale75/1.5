import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# A unit of relative norm one and infinite order

Choose a real embedding of the extension moved by the involution.
A unit small at every other place must be large at this one. Divide
the unit by its conjugate.
-/
namespace ACSP.Arithmetic.Pell
open NumberField NumberField.Units
noncomputable section
variable {E : Type} [Field E] [NumberField E]

theorem separate (v w : InfinitePlace E) (ne : w ≠ v) :
    ∃ u : (𝓞 E)ˣ, w (u : E) < v (u : E) := by
  obtain ⟨u,h⟩ := dirichletUnitTheorem.exists_unit E v
  have pos : 0 ≤ Real.log (v (u : E)) := by
    by_contra! neg
    have all (q : InfinitePlace E) : Real.log (q (u : E)) < 0 := by
      by_cases e : q = v
      · rwa [e]
      exact h _ e
    have bad : ∑ q : InfinitePlace E, (q.mult : ℝ) * Real.log (q (u : E)) < 0 :=
      Finset.sum_neg (fun q _ => mul_neg_of_pos_of_neg
        (by exact_mod_cast InfinitePlace.mult_pos) (all q)) ⟨v,Finset.mem_univ _⟩
    exact (sum_mult_mul_log u).not_lt bad
  exact ⟨u,(Real.log_lt_log_iff (pos_at_place u w) (pos_at_place u v)).mp
    ((h w ne).trans_le pos)⟩

variable [StarRing E]

omit [NumberField E] in
theorem conjugate_integral {x : E} (h : IsIntegral ℤ x) : IsIntegral ℤ (star x) :=
  h.map (starRingAut (R := E)).toRingHom.toIntAlgHom

theorem ratio (φ : E →+* ℝ) (y : E) (ne : star y ≠ y) :
    ∃ u : E, IsIntegral ℤ u ∧ u * star u = 1 ∧ 1 < ‖φ u‖ := by
  let f := Complex.ofRealHom.comp φ
  let g := f.comp (starRingAut (R := E)).toRingHom
  have diff : InfinitePlace.mk g ≠ InfinitePlace.mk f := by
    intro eq
    have same : NumberField.ComplexEmbedding.conjugate f = f := by
      apply RingHom.ext
      intro z
      exact Complex.conj_ofReal (φ z)
    have e : f = g := by
      rcases InfinitePlace.mk_eq_iff.mp eq.symm with h|h
      · exact h
      rwa [same] at h
    exact ne (f.injective (DFunLike.congr_fun e.symm y))
  obtain ⟨u,hu⟩ := separate _ _ diff
  let x : E := u
  have nx : x ≠ 0 := (InfinitePlace.pos_iff.mp (pos_at_place u (InfinitePlace.mk f)))
  have xi : x⁻¹ = algebraMap (𝓞 E) E u.inv := by
    apply inv_eq_of_mul_eq_one_right
    exact (map_mul (algebraMap (𝓞 E) E) u.val u.inv).symm.trans
      (by rw [u.val_inv,map_one])
  have int : IsIntegral ℤ x := u.val.property
  have inv : IsIntegral ℤ x⁻¹ := by rw [xi]; exact u.inv.property
  refine ⟨x * star x⁻¹,int.mul (conjugate_integral inv),?_,?_⟩
  · rw [star_mul,star_star,star_inv₀]
    have ns := star_ne_zero.mpr nx
    field_simp
  have h : ‖φ (star x)‖ < ‖φ x‖ := by
    change ‖(φ (star x) : ℂ)‖ < ‖(φ x : ℂ)‖ at hu
    simpa only [Complex.norm_real] using hu
  rw [star_inv₀,map_mul,map_inv₀,norm_mul,norm_inv,← div_eq_mul_inv]
  exact (one_lt_div (norm_pos_iff.mpr ((map_ne_zero φ).mpr (star_ne_zero.mpr nx)))).mpr h

end
end ACSP.Arithmetic.Pell
