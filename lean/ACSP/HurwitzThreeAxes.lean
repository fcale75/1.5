import ACSP.HurwitzDimensionBound

/-!
# The three commuting signs on a lift of the point mass

Work directly in the space of characters. For a lift u of the
simple submodule, let d be its defect cocycle. Each squared Fourier
operator translates a lift of the point mass by the value of d on
the corresponding axis. The three translations add to zero.
-/
namespace ACSP.Hurwitz.FixedLine
open Module ProductCohomology Inflation
noncomputable section
variable {G k V M P Y : Type} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [AddCommGroup P] [Module k P] [AddCommGroup Y] [Module k Y]
    (τ : G →* V ≃ₗ[k] V) (ρ : G →* M ≃ₗ[k] M) (σ : G →* P ≃ₗ[k] P)

variable [CharP k 2] (L : Line ρ σ)
    (f : Dual k V →ₗ[k] P) (hf : Intertwines τ σ f)
    (w : Fin 3 → G) (l : Fin 3 → Dual k V)
    (stable : ∀ i, pull τ (w i) (l i) = l i)
    (x : P) (axis : ∀ i, σ (w i) x - x = f (l i))
    (bar : ρ ((w 0)^2 * (w 1)^2 * (w 2)^2) = 1)
    (e : G → V) (value : ∀ i, l i (e (w i)) = 1)

include stable axis in
theorem sign_translation (m : M) (hm : L.q m = x)
    (u : Dual k V →ₗ[k] M) (hu : L.q.comp u = f)
    (d : G → V) (defect_eq : ∀ g v, ρ g (u (pull τ g v)) - u v = L.r (v (d g)))
    (i : Fin 3) : ρ ((w i)^2) m = m + L.r (l i (d (w i))) := by
  have h : ρ (w i) m - m - u (l i) ∈ L.r.range := by
    rw [← L.ker,LinearMap.mem_ker,map_sub,map_sub,L.act,hm,axis,
      ← LinearMap.comp_apply L.q u,hu,sub_self]
  obtain ⟨a,ha⟩ := h
  have b : ρ (w i) m = m + u (l i) + L.r a := by rw [ha]; abel
  have c := defect_eq (w i) (l i)
  rw [stable] at c
  rw [sq,map_mul,LinearEquiv.mul_apply,b,map_add,map_add,L.fixed,b,← c]
  have twice (b : M) : b + b = 0 := by
    simpa only [add_smul,one_smul,zero_smul] using
      congrArg (fun t : k => t • b) (CharTwo.add_self_eq_zero (1 : k))
  calc
    _ = m + (ρ (w i) (u (l i)) - u (l i)) + (L.r a + L.r a) + (u (l i) + u (l i)) := by abel
    _ = _ := by rw [twice (L.r a),twice,add_zero,add_zero]

include stable axis bar value in
theorem coefficient_zero (m : M) (hm : L.q m = x)
    (u : Dual k V →ₗ[k] M) (hu : L.q.comp u = f)
    (d : G → V) (defect_eq : ∀ g v, ρ g (u (pull τ g v)) - u v = L.r (v (d g)))
    (a : k) (v : V) (hd : ∀ g, d g = a • e g + diff τ g v) : a = 0 := by
  have step (i : Fin 3) : ρ ((w i)^2) m = m + L.r a := by
    have h : l i (τ (w i) v) = l i v := LinearMap.congr_fun (stable i) v
    rw [sign_translation τ ρ σ L f w l stable x axis m hm u hu d defect_eq,hd,
      diff,map_add,map_smul,value,smul_eq_mul,mul_one,map_sub,h,sub_self,add_zero]
  have h := congrArg (fun t : M ≃ₗ[k] M => t m) bar
  simp only [map_mul,LinearEquiv.mul_apply,step,map_add,L.fixed] at h
  rw [add_assoc,← map_add,CharTwo.add_self_eq_zero,map_zero,add_zero] at h
  apply L.inj
  rw [map_zero]
  exact add_left_cancel (h.trans (add_zero m).symm)

end
end ACSP.Hurwitz.FixedLine
