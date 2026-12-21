import ACSP.GlobalPELPairing

/-! # The completion of the global lattice is the prescribed local lattice -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable {t : ℕ} [Fact t.Prime]
local notation "I" => F →ₐ[ℚ] ℚ_[t]
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] ℚ_[t]
local notation "J" => (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3
local notation "V" => ((QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3) → ℚ_[t]
variable (d : Fin 3 → Fˣ)
open scoped Classical
variable (s : (F →ₐ[ℚ] ℚ_[t]) → (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]))
local notation "k" => ℚ_[t]
local notation "D" => ℚ_[t] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => ℚ_[t] ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "N" => Fintype.card (T) = Module.finrank ℚ E
local notation "U" => Fin 3 → 𝓞 (QuadraticAlgebra F a 0)
variable (b : Fin 3 → QuadraticAlgebra F a 0)

theorem goodBasis_norm (count : N) (x : M) :
    x ∈ Submodule.span ℤ_[t] (Set.range (goodBasis d s count)) ↔
      ∀ z, ‖factorAt d s z * vectorComponents count x z‖ ≤ 1 := by
  rw [goodBasis_span,lattice_span]
  rfl

theorem globalVector_value (count : N) (u : U) (τ : T) (j : Fin 3) :
    vectorComponents count ((1:k) ⊗ₜ[ℚ] globalVector b u) (τ,j) =
      τ (b j) * (EmbeddingPrime.integers τ.toRingHom (u j) : k) := by
  rw [vectorComponents_tmul,one_smul]
  exact map_mul τ _ _

theorem completedSpan_le (count : N) (h : Adapted d s b) :
    completedSpan b t ≤ Submodule.span ℤ_[t] (Set.range (goodBasis d s count)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  rw [SetLike.mem_coe,goodBasis_norm]
  rintro ⟨τ,j⟩
  rw [globalVector_value,← mul_assoc,norm_mul,h,one_mul]
  exact (EmbeddingPrime.integers τ.toRingHom (u j)).property

theorem generate_coordinate (split : SplitAt E t) (j : Fin 3) (v : (T) → ℤ_[t]) :
    ∃ x ∈ completedSpan b t, ∀ (τ : T) (l : Fin 3),
      vectorComponents split.count x (τ,l) = if l = j then τ (b j) * (v τ : k) else 0 := by
  obtain ⟨a,c,e⟩ := split.integral_interpolation v
  let y := fun i => (1:k) ⊗ₜ[ℚ] globalVector b (Pi.single j (a i))
  refine ⟨∑ i, c i • y i,Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single j (a i),rfl⟩)),?_⟩
  intro τ l
  rw [map_sum,Finset.sum_apply]
  have ev (i : T) : vectorComponents split.count (c i • y i) (τ,l) =
      (c i : k) * (τ (b l) * (EmbeddingPrime.integers τ.toRingHom ((Pi.single j (a i) : U) l) : k)) := by
    rw [← IsScalarTower.algebraMap_smul (k),map_smul,Pi.smul_apply]
    unfold y
    rw [globalVector_value]
    rfl
  simp only [ev]
  by_cases eq : l = j
  · subst l
    simp only [Pi.single_eq_same]
    rw [← e τ,PadicInt.coe_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [PadicInt.coe_mul,mul_left_comm]
  simp [eq,Pi.single_eq_of_ne]

theorem completedSpan_eq (split : SplitAt E t) (h : Adapted d s b) :
    completedSpan b t = Submodule.span ℤ_[t] (Set.range (goodBasis d s split.count)) := by
  refine le_antisymm (completedSpan_le d s b split.count h) ?_
  intro x hx
  have hx' := (goodBasis_norm d s split.count x).mp hx
  let f := vectorComponents split.count x
  have nz (j : Fin 3) (τ : T) : τ (b j) ≠ 0 :=
    (map_ne_zero τ).mpr (adapted_ne d s b split h j)
  have small (j : Fin 3) (τ : T) : ‖f (τ,j) / τ (b j)‖ ≤ 1 := by
    have e : factorAt d s (τ,j) * f (τ,j) =
        factorAt d s (τ,j) * τ (b j) * (f (τ,j) / τ (b j)) := by
      rw [mul_assoc,mul_div_cancel₀ _ (nz j τ)]
    have bound : ‖factorAt d s (τ,j) * f (τ,j)‖ ≤ 1 := hx' _
    rwa [e,norm_mul,h,one_mul] at bound
  let v := fun j τ => (⟨_,small j τ⟩ : ℤ_[t])
  choose y mem val using fun j => generate_coordinate b split j (v j)
  have eq : ∑ j, y j = x := by
    apply (vectorComponents split.count).injective
    rw [map_sum]
    funext z
    obtain ⟨τ,l⟩ := z
    rw [Finset.sum_apply,Finset.sum_eq_single l]
    · rw [val,ite_eq_left rfl]
      exact mul_div_cancel₀ _ (nz l τ)
    · intro j _ ne
      rw [val,ite_eq_right ne.symm]
    simp
  exact eq ▸ (completedSpan b t).sum_mem (fun j _ => mem j)

end
end ACSP.Picard.Sim.Geometric
