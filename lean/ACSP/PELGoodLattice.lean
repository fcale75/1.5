import ACSP.SplitPELAction

/-! # Self-dual lattices for the trace polarization at all split primes -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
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

def goodBasis (count : N) : Module.Basis (J) k (M) :=
  (latticeBasis d s).map (vectorComponents count).symm

theorem goodBasis_span (count : N) (x : M) :
    x ∈ Submodule.span ℤ_[t] (Set.range (goodBasis d s count)) ↔
    vectorComponents count x ∈ Submodule.span ℤ_[t] (Set.range (latticeBasis d s)) := by
  rw [Module.Basis.mem_span_iff_repr_mem,Module.Basis.mem_span_iff_repr_mem,
    goodBasis,Module.Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_symm]

theorem goodBasis_integral (count : N) (u : D) (hu : IsIntegral ℤ_[t] u)
    (x : M) (hx : x ∈ Submodule.span ℤ_[t] (Set.range (goodBasis d s count))) :
    scalarAction a k u * x ∈ Submodule.span ℤ_[t] (Set.range (goodBasis d s count)) := by
  rw [goodBasis_span] at hx ⊢
  have h : IsIntegral ℤ_[t] (fun τ : T => component τ u) :=
    hu.map (evaluation ℚ E k)
  rw [show vectorComponents count (scalarAction a k u * x) =
    (fun z => component z.1 u * vectorComponents count x z) from
    funext (vectorComponents_scalar count u x)]
  exact lattice_integral_action d s _ h _ hx

theorem goodBasis_selfDual (count : N) (hs : Section s) (x : M) :
    x ∈ Submodule.span ℤ_[t] (Set.range (goodBasis d s count)) ↔
    ∀ y ∈ Submodule.span ℤ_[t] (Set.range (goodBasis d s count)),
      (PEL.pairing δ (diagonalForm a d)).baseChange k x y ∈ PadicInt.subring t := by
  simp only [goodBasis_span,← localPair_baseChange d count]
  rw [lattice_selfDual d s hs]
  constructor
  · exact fun h y hy => h _ hy
  intro h y hy
  obtain ⟨z,rfl⟩ := (vectorComponents count).surjective y
  exact h z hy

def HasSelfDualBasis (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ)
    (t : ℕ) [Fact t.Prime] : Prop :=
  ∃ b : Module.Basis ((QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3)
      ℚ_[t] (ℚ_[t] ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)),
    let L := Submodule.span ℤ_[t] (Set.range b)
    (∀ u : ℚ_[t] ⊗[ℚ] (QuadraticAlgebra F a 0), IsIntegral ℤ_[t] u →
      ∀ x ∈ L, scalarAction a ℚ_[t] u * x ∈ L) ∧
    (∀ x, x ∈ L ↔ ∀ y ∈ L,
      (PEL.pairing (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
        (diagonalForm a d)).baseChange ℚ_[t] x y ∈ PadicInt.subring t)

theorem selfDual_at_split (split : SplitAt E t) (τ : (I) → E →+* k)
    (ex : ∀ i (x : F), τ i (algebraMap F E x) = i x) : HasSelfDualBasis a d t := by
  let r := fun i => (τ i).toRatAlgHom
  have hs : Section r := fun i => AlgHom.ext (ex i)
  exact ⟨goodBasis d r split.count,goodBasis_integral d r split.count,
    goodBasis_selfDual d r split.count hs⟩

end
end ACSP.Picard.Sim.Geometric
