import ACSP.ClassMassPair

/-! # Definiteness via a common level for the two factors -/
namespace ACSP.ClassSet
open Filter Topology Weil Picard DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X}
local notation "R" => regular A K

namespace ClassData
variable (D : ClassData Γ)
open scoped ComplexConjugate
variable (e : K ≃+* ℂ)

theorem innerValue_definite {x : A → K} (hx : x ∈ forms Γ K)
    (zero : D.innerValue e x x = 0) : x = 0 := by
  obtain ⟨W,hW⟩ := open_fixed (σ := R) hx.2
  have ev : ∀ᶠ U : OpenSubgroup A in atBot, D.total U (product e x x) = 0 :=
    D.mean_zero (product_mem e hx hx) zero
  obtain ⟨U,eq,le,sub⟩ := (ev.and ((eventually_le_atBot D.base).and
    (eventually_le_atBot W))).exists
  have cp := D.compact.of_isClosed_subset U.isClosed le
  let _ : Fintype (Classes Γ U.toSubgroup) := @Fintype.ofFinite _ (D.fin U)
  have pos (c : Classes Γ U.toSubgroup) : 0 < (classWeight Γ U.toSubgroup c : ℝ) := by
    exact_mod_cast (wholePlace U cp 1).weight_pos (Γ := Γ) c
  change (∑ c : Classes Γ U.toSubgroup,
    (classWeight Γ U.toSubgroup c : K) * product e x x c.out) = 0 at eq
  have z : (∑ c : Classes Γ U.toSubgroup,
      (classWeight Γ U.toSubgroup c : ℝ) * Complex.normSq (e (x c.out))) = 0 := by
    apply Complex.ofReal_injective
    have h := congrArg e eq
    simp only [map_sum,map_mul,map_ratCast,product,RingEquiv.apply_symm_apply,
      Complex.mul_conj,map_zero] at h
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ratCast,
      Complex.ofReal_zero] using h
  have kill := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
    mul_nonneg (pos c).le (Complex.normSq_nonneg (e (x c.out))))).mp z
  funext a
  let c := DoubleCoset.mk Γ U.toSubgroup a
  have hz := (mul_eq_zero.mp (kill c (Finset.mem_univ c))).resolve_left (pos c).ne'
  have h : x c.out = 0 := e.injective ((Complex.normSq_eq_zero.mp hz).trans (map_zero e).symm)
  obtain ⟨γ,hγ,u,hu,r⟩ := mk_out_eq_mul Γ U.toSubgroup a
  change x (DoubleCoset.mk Γ U.toSubgroup a).out = 0 at h
  rw [r,mul_assoc,hx.1 γ hγ] at h
  exact (congrFun (hW u (sub hu)) a).symm.trans h

end ClassData

end
end ACSP.ClassSet

