import ACSP.OddSquareTraces

/-! # The residual polynomial determines both coefficients in characteristic zero
on elements of odd order in both images. -/
namespace ACSP.Hecke.Wild
open Matrix OddDivision
noncomputable section
local notation "K" => PadicAlgCl 2
variable {k G : Type} [Field k] [CharP k 2] [Group G] {π : order (PadicAlgCl 2) →+* k}
    {ρ τ : G →* GL (Fin 2) (PadicAlgCl 2)} {σ : G →* GL (Fin 2) k}

theorem odd_polynomial_lift (a : ∀ g, ReducesPolynomial π (ρ g) (σ g))
    (b : ∀ g, ReducesPolynomial π (τ g) (σ g)) (g : G)
    (p : ∃ n : ℕ, Odd n ∧ ρ g ^ n = 1) (q : ∃ n : ℕ, Odd n ∧ τ g ^ n = 1) :
    (ρ g).val.trace = (τ g).val.trace ∧ (ρ g).val.det = (τ g).val.det := by
  obtain ⟨m,hm,h⟩ := p
  obtain ⟨n,hn,l⟩ := q
  have period (f : G →* GL (Fin 2) K) (t : Matrix (Fin 2) (Fin 2) K → K)
      (z : f g ^ (m*n) = 1) :
      Function.Periodic (fun i : ℕ => t (f (g^i)).val) (m*n) := by
    intro i
    simp only [pow_add,map_mul,_root_.map_pow,z,mul_one]
  have u : ρ g ^ (m*n) = 1 := by rw [pow_mul,h,one_pow]
  have v : τ g ^ (m*n) = 1 := by rw [Nat.mul_comm,pow_mul,l,one_pow]
  have det (i : ℕ) : (ρ (g^i)).val.det = (τ (g^i)).val.det := by
    apply odd_cycle (hm.mul hn) (period ρ Matrix.det u) (period τ Matrix.det v)
      (fun j => ⟨_,(a (g^j)).2,(b (g^j)).2⟩) _ i
    intro j
    rw [Nat.mul_comm 2,pow_mul,_root_.map_pow ρ,_root_.map_pow τ,
      Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,det_pow,det_pow]
  have tr (i : ℕ) : (ρ (g^i)).val.trace = (τ (g^i)).val.trace := by
    apply odd_cycle (hm.mul hn) (period ρ Matrix.trace u) (period τ Matrix.trace v)
      (fun j => ⟨_,(a (g^j)).1,(b (g^j)).1⟩) _ i
    intro j
    rw [Nat.mul_comm 2,pow_mul,_root_.map_pow ρ,_root_.map_pow τ,
      Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    have eq := twice_det (ρ (g^j)).val
    rw [det j] at eq
    linear_combination eq - twice_det (τ (g^j)).val
  simpa only [pow_one] using And.intro (tr 1) (det 1)

end
end ACSP.Hecke.Wild
