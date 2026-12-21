import ACSP.ScaledWeil
import ACSP.SplitParameters

/-!
# The local data at the split auxiliary prime

A nontrivial residue character with values in a field of
characteristic two forces the residue prime to be odd. The conductor
already chosen for the definite quotient supplies the local model.
-/
namespace ACSP.OddDivision.Parameters
open Sp Sp.Parameter
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {t : ℕ} [Fact t.Prime] (p : Parameters k t)

include p in
theorem odd_prime : t ≠ 2 := by
  rintro rfl
  obtain ⟨a,ne⟩ := p.cond.nt
  have zero : p.ψ₀ 0 = 1 := by
    have e := p.cond.plus 0 0
    rw [zero_add] at e
    exact mul_left_cancel ((mul_one _).trans e).symm
  have sq : (p.ψ₀ a : k)^2 = (1:k)^2 := by
    rw [← Units.val_pow_eq_pow_val,pow_two,← p.cond.plus,CharTwo.add_self_eq_zero,zero,
      Units.val_one,one_pow]
  apply ne
  apply Units.ext
  rw [Units.val_one]
  simpa only [CharTwo.neg_eq,or_self] using sq_eq_sq_iff_eq_or_eq_neg.mp sq

omit [CharP k 2] in
theorem base_of_odd (odd : t ≠ 2) : Base (PadicInt.subring t) p.ψ := by
  refine ⟨p.cond.add,⟨fun a => (PadicInt.mem_subring_iff t).mp,?_⟩,p.cond.trivial,
    fun a h => p.cond.conductor a (fun b => h b b.property),?_⟩
  · have eq : (PadicInt.subring t : Set ℚ_[t]) = Metric.closedBall 0 1 := by
      ext x
      rw [Metric.mem_closedBall,dist_zero_right]
      exact PadicInt.mem_subring_iff t
    rw [eq]
    exact (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).2
  · have ct := (Fact.out : t.Prime).coprime_iff_not_dvd.mpr
      (show ¬t ∣ 2 from Nat.not_dvd_of_pos_of_lt (by decide)
        ((Fact.out : t.Prime).two_le.lt_of_ne (Ne.symm odd)))
    have norm : ‖(2:ℚ_[t])‖ = 1 := by simpa using Padic.norm_natCast_eq_one_iff.mpr ct
    apply (PadicInt.mem_subring_iff t).mpr
    rw [norm_inv,norm,inv_one]

theorem base : Base (PadicInt.subring t) p.ψ := p.base_of_odd p.odd_prime

end
end ACSP.OddDivision.Parameters
