import Transport

/-! # Comparing the two Schrödinger actions, including the central coordinate -/
namespace ACSP.Sp.Parameter.ClassicalModel
open Matrix Weil
noncomputable section
attribute [local instance] forwardPair reversePair

variable {I K P E : Type} [Fintype I] [Fintype K] [Field E]
    [NontriviallyNormedField P] (e : I ≃ K) (ι : E ≃+* ℂ)
    {χ : Multiplicative P →* Eˣ} (lc : IsLocallyConstant (fun a => χ (.ofAdd a)))

def operator (ψ : AddChar P ℂ) (v : Vec K P) (f : (K → P) → ℂ) (x : K → P) : ℂ :=
  ψ (∑ i, v (Sum.inr i) * (x i - v (Sum.inl i) / 2)) *
    f (fun i => x i - v (Sum.inl i))

theorem transport_S (v : Vec I P) (f : Test E I P) :
    (transportEquiv e ι (S lc v 0 f)).val =
      operator (character ι χ) (phase e v) (transportEquiv e ι f).val := by
  obtain ⟨u,y,rfl⟩ := Sp.split v
  funext x
  change ι ((S lc (Sum.elim u y) 0 f).val (x ∘ e)) =
    ι (χ (.ofAdd (∑ j, u (e.symm j) * (x j - y (e.symm j) / 2)))).val *
    ι (f.val ((fun j => x j - y (e.symm j)) ∘ e))
  rw [apply_pair, zero_add, map_mul, ← e.sum_comp (fun j => u (e.symm j) * (x j - y (e.symm j) / 2))]
  have h : (fun j => x j - y (e.symm j)) ∘ e = x ∘ e - y := by
    funext i
    simp
  rw [h]
  simp [dotProduct,div_eq_mul_inv,mul_comm]

theorem central (v : Vec I P) (t : P) (f : Test E I P) :
    S lc v t f = (χ (.ofAdd t)).val • S lc v 0 f := by
  obtain ⟨u,y,rfl⟩ := Sp.split v
  apply Subtype.ext
  funext x
  change _ = (χ (.ofAdd t)).val * (S lc (Sum.elim u y) 0 f).val x
  rw [apply_pair,apply_pair,zero_add,ofAdd_add,map_mul,Units.val_mul,mul_assoc]

variable [DecidableEq I] [DecidableEq K]
    {G : Type} [Group G] (p : G →* GroupSp K P)
    (π : G →* Test ℂ K P ≃ₗ[ℂ] Test ℂ K P)

theorem transport_covariance
    (cov : ∀ g v f h, (h : Test ℂ K P).val = operator (character ι χ) v (f : Test ℂ K P).val →
      (π g h).val = operator (character ι χ) (act (p g) v) (π g f).val)
    (g : G) (v : Vec I P) (t : P) (f : Test E I P) :
    back (transportEquiv e ι) (π g) (S lc v t f) =
    S lc (act (change e (p g)) v) t (back (transportEquiv e ι) (π g) f) := by
  rw [central, central lc _ t (back _ _ f),map_smul]
  congr 1
  apply (transportEquiv e ι).injective
  rw [back_apply]
  apply Subtype.ext
  rw [transport_S,phase_action,back_apply]
  exact cov g _ _ _ (transport_S e ι lc v f)

end
end ACSP.Sp.Parameter.ClassicalModel
