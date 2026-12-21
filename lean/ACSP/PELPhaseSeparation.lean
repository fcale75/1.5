import ACSP.PELDiagonalPoint

/-! # Reading a positive tangent vector at one real place -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))

variable (L : RealStructures a d)
local notation "CC" => ℂ ⊗[ℝ] ℂ
local notation "W" => ℂ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "X₀" => Module.End ℂ (ℂ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0))
local notation "J₀" => structureOver d L ℂ
local notation "P₀" => pelTangent (a := a) d ℂ
open scoped Classical
local notation "Emb" => (QuadraticAlgebra F a 0) →ₐ[ℚ] ℂ
local notation "Idx" => ((QuadraticAlgebra F a 0) →ₐ[ℚ] ℂ) × Fin 3
local notation "pol" => LinearMap.BilinForm.baseChange ℂ (pairing δ (diagonalForm a d))
local notation "coords" => vectorComponents (AlgHom.card ℚ (QuadraticAlgebra F a 0) ℂ)
variable (σ : F →+* ℝ) (neg : σ (d 0).val < 0) (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)
local notation "tgt" => positiveTangent d L

def DiagonalPoint : Prop := ∀ ν : F →+* ℝ,
  ∃ τ : Emb, extendsReal τ.toRingHom ν ∧ PhaseBlock d L τ (fun i => ν (d i).val)

include ha in
theorem diagonalPoint_exists : ∃ N : RealStructures a d, DiagonalPoint d N := by
  let b := Module.finBasis ℚ F
  choose φ ext hp using fun j => positive_extension ha (real b j)
  obtain ⟨N,h⟩ := diagonal_phases ha d b φ ext hp
  refine ⟨N,fun ν => ?_⟩
  obtain ⟨j,rfl⟩ := (Inversion.Index.real_bijective b).surjective ν
  exact ⟨(φ j).toRatAlgHom,ext j,h j⟩

theorem phase_separates {X : X₀} (h : X ∈ tgt)
    (zero : ∀ ν : F →+* ℝ, ∃ τ : Emb, extendsReal τ.toRingHom ν ∧
      ∀ i j : Fin 3, coords (X (cmVector (τ,i))) (τ,j) = 0) : X = 0 := by
  have all (υ : Emb) (i : Fin 3) : X (cmVector (υ,i)) = 0 := by
    obtain ⟨ν,hν⟩ := restriction υ.toRingHom
    obtain ⟨τ,ht,van⟩ := zero ν
    have eq : below υ = below τ := AlgHom.ext fun x => (hν x).trans (ht x).symm
    rcases Geometric.pair eq with e | e
    · subst υ
      exact cmVector_maps_zero d h.1 van i
    subst υ
    apply cmVector_maps_zero d h.1
    intro j k
    exact conjugate_zero d L h (u := (τ,k)) (v := (τ,j)) (van k j)
  apply LinearMap.ext
  intro x
  change X x = 0
  rw [← cmVector_expand x,map_sum]
  exact Finset.sum_eq_zero fun z _ => by rw [map_smul,all z.1 z.2,smul_zero]

def twoEntries (τ : Emb) : (tgt) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun X j := coords (X.val (cmVector (τ,0))) (τ,j.succ)
  map_add' X Y := by
    funext j
    simp only [Submodule.coe_add,LinearMap.add_apply,map_add,Pi.add_apply]
  map_smul' s X := by
    funext j
    simp only [Submodule.coe_smul_of_tower,LinearMap.smul_apply,map_smul,
      Pi.smul_apply,RingHom.id_apply]

end
end ACSP.Picard.Sim.PEL

