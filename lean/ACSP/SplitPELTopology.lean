import ACSP.SplitTensorTopology

/-! # The topology of the split factor at the auxiliary prime -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F]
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

open Topology
set_option maxHeartbeats 1900000
variable {X : Type} [TopologicalSpace X]

theorem companion_value (H A B : GL (Fin 3) k) (m : kˣ)
    (h : A.valᵀ * H.val * B.val = m.val • H.val) :
    B.val = (H⁻¹).val * ((A⁻¹).valᵀ * (m.val • H.val)) := by
  rw [← h,← Matrix.mul_assoc (A⁻¹).valᵀ,← Matrix.mul_assoc (A⁻¹).valᵀ,← transpose_mul,Units.mul_inv,
    transpose_one,one_mul,← Matrix.mul_assoc,Units.inv_mul,one_mul]

theorem continuous_companion (H : GL (Fin 3) k) (A B : X → GL (Fin 3) k) (m : X → kˣ)
    (h : ∀ x, (A x).valᵀ * H.val * (B x).val = (m x).val • H.val)
    (ha : Continuous A) (hm : Continuous m) : Continuous (fun x => (B x).val) := by
  simp only [fun x => companion_value H (A x) (B x) (m x) (h x)]
  exact continuous_const.matrix_mul ((Units.continuous_val.comp ha.inv).matrix_transpose.matrix_mul
    ((Units.continuous_val.comp hm).smul continuous_const))

theorem continuous_all_blocks (count : N) (hs : Section s)
    (f : X → groupOver k a d)
    (h : Continuous (fun x => splitOver k d count s hs (f x))) :
    Continuous (fun x => (f x).val.2.val) := by
  apply (continuous_split_matrix count (fun x => (f x).val.2)).mpr
  intro τ
  have A (i : I) : Continuous (fun x => blocks k count (f x).val.2 (s i)) :=
    (continuous_apply i).comp h.snd
  rcases pair (hs (below τ)).symm with e | e
  · rw [e]
    exact Units.continuous_val.comp (A _)
  rw [e]
  exact continuous_companion (gramOver k d (below (s (below τ))))
    (fun x => blocks k count (f x).val.2 (s (below τ)))
    (fun x => blocks k count (f x).val.2 (bar (s (below τ)))) (fun x => (f x).val.1)
    (fun x => (block_equations k d count _ _).mp (f x).property (s (below τ)))
    (A _) h.fst

theorem continuous_pel_split (count : N) (hs : Section s) (f : X → groupOver k a d) :
    Continuous (fun x => splitOver k d count s hs (f x)) ↔ Continuous f := by
  constructor
  · intro h
    have hi : Continuous (fun x => splitOver k d count s hs ((f x)⁻¹)) := by
      simp only [map_inv]
      exact h.inv
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    exact h.fst.prodMk (Units.continuous_iff.mpr ⟨continuous_all_blocks d s count hs f h,
      continuous_all_blocks d s count hs (fun x => (f x)⁻¹) hi⟩)
  intro h
  have hv := continuous_subtype_val.comp h
  refine hv.fst.prodMk (continuous_pi fun i => ?_)
  have hm := Units.continuous_iff.mp hv.snd
  exact Units.continuous_iff.mpr
    ⟨(continuous_split_matrix count (fun x => (f x).val.2)).mp hm.1 (s i),
     (continuous_split_matrix count (fun x => (f x).val.2⁻¹)).mp hm.2 (s i)⟩

def splitPEL (count : N) (hs : Section s) :
    groupOver k a d ≃ₜ* kˣ × ((I) → GL (Fin 3) k) where
  toMulEquiv := splitOver k d count s hs
  continuous_toFun := (continuous_pel_split d s count hs id).mpr continuous_id
  continuous_invFun := by
    apply (continuous_pel_split d s count hs (splitOver k d count s hs).symm).mp
    simp only [MulEquiv.apply_symm_apply]
    exact continuous_id

end
end ACSP.Picard.Sim.Geometric

