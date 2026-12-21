import ACSP.TwoTraceTriangular

/-! # Trace criterion for reducibility in dimension two

If the image is noncommutative, choose a nonidentity commutator. Its
unique eigenline is preserved by every element since the additive
commutator has zero determinant. Otherwise any nonscalar element supplies
a common eigenline. -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix commutatorElement
noncomputable section
variable {G k : Type} [Group G] [Field k] (ρ : G →* GL (Fin 2) k)

theorem trace_split_commuting [IsAlgClosed k] (ab : ∀ g h, ρ g * ρ h = ρ h * ρ g) :
    ∃ α β : G →* kˣ, ∀ g, (ρ g).val.trace = (α g).val + (β g).val := by
  by_cases sc : ∀ g, ∃ a : k, (ρ g).val = a • (1 : Two k)
  · apply upper_trace
    intro g
    obtain ⟨a,ha⟩ := sc g
    simp [ha]
  push Not at sc
  obtain ⟨g,hg⟩ := sc
  obtain ⟨B,up⟩ := upper_one_element ρ g
  let σ := basisChange ρ B
  have all (x : G) : (σ x).val 1 0 = 0 := by
    have e : (σ g).val * (σ x).val = (σ x).val * (σ g).val := by
      rw [← Units.val_mul,← Units.val_mul]
      exact congrArg Units.val (congrArg (MulAut.conj B) (ab g x) |>
        fun h => (map_mul (MulAut.conj B) (ρ g) (ρ x)).symm.trans (h.trans (map_mul _ _ _)))
    by_contra nz
    change (σ g).val 1 0 = 0 at up
    have a := congrArg (fun M : Two k => M 0 0) e
    have b := congrArg (fun M : Two k => M 1 0) e
    simp only [Matrix.mul_apply,Fin.sum_univ_two,up,mul_zero,zero_mul,zero_add,add_zero] at a b
    have z : (σ g).val 0 1 = 0 := by
      rw [mul_comm ((σ x).val 0 0)] at a
      exact (mul_eq_zero.mp (add_eq_left.mp a)).resolve_right nz
    have eq := mul_right_cancel₀ nz (b.trans (mul_comm _ _))
    have scalar : (σ g).val = (σ g).val 0 0 • (1 : Two k) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [up,z,eq]
    apply hg ((σ g).val 0 0)
    have back : ρ g = B⁻¹ * σ g * B := by
      change _ = B⁻¹ * (B * ρ g * B⁻¹) * B
      group
    rw [back,Units.val_mul,Units.val_mul,scalar,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,← Units.val_mul,inv_mul_cancel,Units.val_one]
    simp
  obtain ⟨a,b,t⟩ := upper_trace σ all
  exact ⟨a,b,fun x => (trace_change B x).symm.trans (t x)⟩

theorem trace_split_commutators [IsAlgClosed k]
    (un : ∀ g h : G, (ρ ⁅g,h⁆).val.trace = 2) :
    ∃ α β : G →* kˣ, ∀ g, (ρ g).val.trace = (α g).val + (β g).val := by
  by_cases ab : ∀ g h, ρ g * ρ h = ρ h * ρ g
  · exact trace_split_commuting ρ ab
  push Not at ab
  obtain ⟨g,h,ne⟩ := ab
  obtain ⟨B,up⟩ := upper_one_element ρ ⁅g,h⁆
  let σ := basisChange ρ B
  let A := (σ ⁅g,h⁆).val
  change A 1 0 = 0 at up
  have t : A 0 0 + A 1 1 = 2 := (trace_fin_two A).symm.trans
    ((trace_change B _).trans (un g h))
  have d : A.det = 1 := by
    change (GeneralLinearGroup.det (σ ⁅g,h⁆)).val = 1
    rw [map_commutatorElement,map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    rfl
  rw [det_fin_two,up,mul_zero,sub_zero] at d
  have a : A 0 0 = 1 := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination A 0 0 * t - d
  have b : A 1 1 = 1 := by simpa only [a,one_mul] using d
  have nz : A 0 1 ≠ 0 := by
    intro z
    have one : σ ⁅g,h⁆ = 1 := by
      apply Units.ext
      change A = (1 : Two k)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [up,a,b,z]
    have eq : ρ ⁅g,h⁆ = 1 :=
      (map_eq_one_iff _ (MulAut.conj B).injective).mp one
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at eq
    exact ne eq
  have all (x : G) : (σ x).val 1 0 = 0 := by
    have e : (A * (σ x).val - (σ x).val * A).det = 0 :=
      det_additive_commutator σ ((trace_change B _).trans (un ⁅g,h⁆ x))
    simp only [det_fin_two,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,
      up,a,b,mul_one,one_mul,mul_zero,zero_mul,zero_add,add_zero] at e
    apply (mul_eq_zero.mp (show A 0 1 * (σ x).val 1 0 = 0 from ?_)).resolve_left nz
    apply sq_eq_zero_iff.mp
    linear_combination -e
  obtain ⟨α,β,tr⟩ := upper_trace σ all
  exact ⟨α,β,fun x => (trace_change B x).symm.trans (tr x)⟩

end
end ACSP.TwoLines
