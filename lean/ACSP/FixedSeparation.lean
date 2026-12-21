import ACSP.SurfaceSeparation
import ACSP.FixedBetti

/-! # A criterion on one surface using only finite sums of pullbacks

No choice of an action on smooth representations or of evaluations
of that action occurs in the hypothesis. The three torus coordinates
are tested directly on the same principal unit.
-/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E

open Sim.PEL

def FixedSeparation (c : Fˣ) : Prop :=
  let d : Fin 3 → Fˣ := ![c,1,1]
  (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → SplitAt E t →
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    ∃ Y : Sim.Domain (Sim.GU (diagonalForm a d)), Realizes d Y ∧
      Sim.Away.Quadratic.separated t (diagonalForm a d) (AlgebraicClosure (ZMod ℓ)) τ Y

variable {a σ} {c : Fˣ}

set_option maxHeartbeats 2600000 in
theorem FixedSeparation.fixed (van : FixedSeparation a c)
    (hc : σ c.val < 0) (oc : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val) :
    FixedUnitary a σ := by
  intro ha cm
  refine ⟨c,hc,oc,?_⟩
  let d : Fin 3 → Fˣ := ![c,1,1]
  have neg : σ (d 0).val < 0 := hc
  have pos (i : Fin 3) (ne : i ≠ 0) : 0 < σ (d i).val := by
    fin_cases i
    · exact (ne rfl).elim
    · simp [d]
    · simp [d]
  have other (ν : F →+* ℝ) (n : ν ≠ σ) (i : Fin 3) : 0 < ν (d i).val := by
    fin_cases i <;> simp [d,oc ν n]
  intro ℓ hl
  obtain ⟨b,h⟩ := van ha cm ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  have : Nonempty (F →ₐ[ℚ] ℚ_[t]) := Fintype.card_pos_iff.mp
    (by rw [hf.count]; exact Module.finrank_pos)
  have cov := EmbeddingPrime.quadratic hf τ ex
  obtain ⟨Y,hY,v⟩ := h t gt large ne st τ ex
  obtain ⟨φ,u,hp⟩ := positive_extension ha σ
  obtain ⟨R,hr⟩ := complex_basis (fun i => σ (d i).val) neg pos
  have eq : Sim.pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d) :=
    hr.trans (form_at u d).symm
  obtain ⟨f,hf⟩ := Realizes.equivariant d hY (realizes_polarized ha d σ other φ u hp eq)
  let g := f.trans (toBall φ (conjugate_quadratic ha φ) eq)
  have act (x : Sim.GU (diagonalForm a d)) (z : Y.D) : g (x • z) = x • g z := by
    rw [show g (x • z) = toBall φ (conjugate_quadratic ha φ) eq (f (x • z)) from rfl,
      hf,toBall_act]
    rfl
  have bounds := transfer_bounds (Y := Y) (Y' := domainAt φ (conjugate_quadratic ha φ) eq)
    g act (all_bounds ha u eq other)
  exact Sim.Away.Quadratic.spectral_of_separated t
    (A := GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)) Y bounds cov
    (CharP.cast_ne_zero_of_ne_of_prime (AlgebraicClosure (ZMod ℓ)) (Fact.out : t.Prime) ne) v

set_option maxHeartbeats 1900000 in
theorem FixedBetti.separation (van : FixedBetti a σ c)
    (hc : σ c.val < 0) (oc : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val) :
    FixedSeparation a c := by
  intro ha cm
  let d : Fin 3 → Fˣ := ![c,1,1]
  have neg : σ (d 0).val < 0 := hc
  have pos (i : Fin 3) (ne : i ≠ 0) : 0 < σ (d i).val := by
    fin_cases i
    · exact (ne rfl).elim
    · simp [d]
    · simp [d]
  have other (ν : F →+* ℝ) (n : ν ≠ σ) (i : Fin 3) : 0 < ν (d i).val := by
    fin_cases i <;> simp [d,oc ν n]
  have dim := variations_dimension d (Module.finBasis ℚ F) σ neg pos other
  intro ℓ hl
  obtain ⟨b,h⟩ := van ha cm neg pos other (diagonal_polarized ha d σ)
    (Sim.Geometric.pel_functor d) (Sim.Geometric.reduced_simple d a)
    (Sim.Geometric.simple_geometric d a) (by rw [dim]; decide) ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  have : Nonempty (F →ₐ[ℚ] ℚ_[t]) := Fintype.card_pos_iff.mp
    (by rw [hf.count]; exact Module.finrank_pos)
  have cov := EmbeddingPrime.quadratic hf τ ex
  obtain ⟨P,Y,hY,v⟩ := h t gt large ne st τ ex cov (Sim.Geometric.split_functor d st τ ex)
    (Sim.Geometric.selfDual_at_split d st τ ex) (Sim.Geometric.integral_model d st τ ex)
  exact ⟨Y,hY,Sim.Away.Quadratic.separated_of_localized t _
    (CharP.cast_ne_zero_of_ne_of_prime (AlgebraicClosure (ZMod ℓ)) (Fact.out : t.Prime) ne)
    P v⟩

end
end ACSP.Picard
