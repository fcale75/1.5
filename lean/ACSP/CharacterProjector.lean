import ACSP.InertialCenter

/-! # Recovering distinct characters from ordinary traces

On a compact group admitting a normalized average over k, the projector
for each of the proposed characters has trace one. Hence each character
occurs, even when the characteristic of k divides the dimension. -/
namespace ACSP.Wild.Average
open Matrix
open scoped Matrix
noncomputable section
variable {N k J : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [Field k] [Fintype J] [DecidableEq J] (A : Average N k)

omit [IsTopologicalGroup N] in
theorem orthogonal (χ ψ : N →* kˣ) (lc : IsLocallyConstant χ) (sm : IsLocallyConstant ψ)
    (ne : ∃ x, χ x ≠ ψ x) :
    A.integral (fun g => (χ g).val * (ψ g⁻¹).val) = 0 := by
  obtain ⟨x,hx⟩ := ne
  let f (g : N) := (χ g).val * (ψ g⁻¹).val
  have localf : IsLocallyConstant f := by
    have h := (lc.prodMk sm).comp (fun p => p.1.val * (p.2⁻¹).val)
    simpa only [f,map_inv,Function.comp_def] using h
  have e : (fun g => f (g*x)) = f x • f := by
    ext g
    simp only [f,Pi.smul_apply,smul_eq_mul,map_mul,_root_.mul_inv_rev,Units.val_mul]
    ring
  have eq := A.right f localf x
  rw [e,map_smul,smul_eq_mul] at eq
  by_contra h
  have one : f x = 1 := mul_right_cancel₀ (show A.integral f ≠ 0 from h)
    (eq.trans (one_mul _).symm)
  exact hx (mul_inv_eq_one.mp (show χ x * (ψ x)⁻¹ = 1 by
    apply Units.ext
    rw [← map_inv]
    exact one))

variable (ρ : N →* GL J k) (χ : J → N →* kˣ)

omit [IsTopologicalGroup N] in
theorem projector_trace (lc : ∀ i, IsLocallyConstant (χ i))
    (tr : ∀ g, (ρ g).val.trace = ∑ i, (χ i g).val)
    (a : N) (sep : Function.Injective (fun i => χ i a)) (i : J) :
    ∑ j, A.integral (fun g => (χ i g).val * (ρ g⁻¹).val j j) = 1 := by
  have eq : (∑ j, fun g : N => (χ i g).val * (ρ g⁻¹).val j j) =
      ∑ j, fun g : N => (χ i g).val * (χ j g⁻¹).val := by
    funext g
    rw [Finset.sum_apply,Finset.sum_apply,← Finset.mul_sum,← Finset.mul_sum]
    exact congrArg ((χ i g).val * ·) (tr g⁻¹)
  rw [← map_sum,eq,map_sum,Finset.sum_eq_single i]
  · convert A.one using 2
    funext g
    rw [map_inv,← Units.val_mul,mul_inv_cancel]
    rfl
  · intro j _ ne
    exact A.orthogonal (χ i) (χ j) (lc i) (lc j) ⟨a,fun e => ne (sep e).symm⟩
  · simp

theorem projector_column (sm : IsLocallyConstant ρ) (lc : ∀ i, IsLocallyConstant (χ i))
    (i j : J) (x : N) :
    let v := fun r => A.integral (fun g => (χ i g).val * (ρ g⁻¹).val r j)
    (ρ x).val *ᵥ v = (χ i x).val • v := by
  intro v
  funext r
  let f (g : N) := (χ i g).val * (ρ g⁻¹).val r j
  have cf : IsLocallyConstant f :=
    ((lc i).prodMk (sm.comp_continuous continuous_inv)).comp
      (fun p => p.1.val * p.2.val r j)
  have e : (∑ l, (ρ x).val r l • (fun g : N => (χ i g).val * (ρ g⁻¹).val l j)) =
      (χ i x).val • (fun g => f (g * x⁻¹)) := by
    funext g
    simp only [f,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,_root_.mul_inv_rev,inv_inv,
      map_mul,Units.val_mul,Matrix.mul_apply]
    rw [← mul_assoc,← Units.val_mul,← Units.val_mul,mul_left_comm (χ i x),
      ← map_mul,mul_inv_cancel,map_one,mul_one,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h := congrArg A.integral e
  simp only [map_sum,map_smul,A.right f cf,smul_eq_mul] at h
  exact h

end
end ACSP.Wild.Average
