import ACSP.TernarySimilarity
import ACSP.FullSimilarity
import ACSP.SurfaceVanishing

/-! # A single ternary unitary group suffices over any totally real field -/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E

def FixedUnitary : Prop :=
  (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
    ∃ c : Fˣ, σ c.val < 0 ∧ (∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → SplitAt E t →
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
      (Sim.Away.full t (diagonalForm a ![c,1,1])).spectral (AlgebraicClosure (ZMod ℓ)) τ

variable {a σ}

omit [NumberField F] [IsTotallyReal F] [Fact (∀ r : F, r^2 ≠ a + 0*r)] in
theorem three_entries (d : Fin 3 → Fˣ) :
    diagonalForm a d = diagonal ![ι (d 0).val,ι (d 1).val,ι (d 2).val] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [diagonalForm,gramMatrix]

omit [IsTotallyReal F] in
theorem similar_to_fixed (na : a ≠ 0) {c : Fˣ} (hc : σ c.val < 0)
    (oc : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val)
    (d : Fin 3 → Fˣ) (neg : σ (d 0).val < 0)
    (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) :
    ∃ (A : GL (Fin 3) E) (s : F), s ≠ 0 ∧
      Sim.pullForm A (diagonalForm a d) = ι s • diagonalForm a ![c,1,1] := by
  have p (i : Fin 3) (ne : i ≠ 0) (τ : F →+* ℝ) : 0 < τ (d i).val := by
    by_cases h : τ = σ
    · exact h.symm ▸ pos i ne
    exact other τ h i
  have pc (τ : F →+* ℝ) : 0 < τ (c.val / (d 0).val) := by
    rw [map_div₀]
    by_cases h : τ = σ
    · rw [h]
      exact div_pos_of_neg_of_neg hc neg
    exact div_pos (oc τ h) (other τ h 0)
  obtain ⟨A,s,ns,h⟩ := Sim.ternary_diagonal na (d 0).ne_zero (d 1).ne_zero (d 2).ne_zero
    c.ne_zero pc (p 1 (by decide)) (p 2 (by decide))
  refine ⟨A,s,ns,?_⟩
  rw [three_entries,three_entries]
  simpa using h

omit [IsTotallyReal F] in
theorem FixedUnitary.unitary (fixed : FixedUnitary a σ)
    (ha : ∀ ν : F →+* ℝ, ν a < 0) : UnitaryVanishing a σ := by
  intro cm ℓ hl
  obtain ⟨c,hc,oc,v⟩ := fixed ha cm
  obtain ⟨b,h⟩ := v ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st d neg pos other τ ex
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  obtain ⟨i⟩ : Nonempty (F →ₐ[ℚ] ℚ_[t]) :=
    Fintype.card_pos_iff.mp (by rw [hf.count]; exact Module.finrank_pos)
  have na : a ≠ 0 := fun e => (ha σ).ne (by rw [e,map_zero])
  obtain ⟨A,s,ns,sim⟩ := similar_to_fixed na hc oc d neg pos other
  exact Sim.Away.full_spectral A ns sim i (h t gt large ne st τ ex)

end
end ACSP.Picard
