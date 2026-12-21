import ACSP.TowerScalarComparison
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Ordinary degree one on double quotients after extension of scalars

Finiteness over the prime field can be taken on the geometric side.
The result uses naturality only for pullbacks at principal levels. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular
open scoped TensorProduct
noncomputable section
variable {I Γ R D F : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    [Field F] {t : ℕ} [Fact t.Prime] [Fintype I]
    {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module F (B q)]
    {T : PullSystem t I F B}
    (k : Type) [Field k] [Algebra F k]
local notation "K" => LocalLevel.principal t I
local notation "X" q => Space δ τ U D (K q)
local notation "S" L => LocalTower.restriction (cohomology δ τ U D L)
variable (f : FiniteComparison (cohomology δ τ U D F).restriction T) (fin : ∀ q, Finite (B q))

include f fin in
theorem finite_singular (q : ℕ) : Finite (H1 (X q) F) := by
  let _ := fin q
  exact Finite.of_injective _ (f.injective q (full_neat_pro q))

def toTensor (q : ℕ) : H1 (X q) k ≃ₗ[k] k ⊗[F] H1 (X q) F :=
  let _ := finite_singular f fin q
  (scalarExtension F k (X q)).symm

theorem toTensor_tmul (q : ℕ) (r : k) (x : H1 (X q) F) :
    toTensor k f fin q (r • extendClass k F _ x) = r ⊗ₜ[F] x := by
  rw [← extend_tmul F k]
  exact (toTensor k f fin q).apply_symm_apply _

def singularTensor : FiniteComparison (S k) ((S F).extend k) where
  map q _ := (toTensor k f fin q).toLinearMap
  injective q _ := (toTensor k f fin q).injective
  natural := by
    intro n q a h hn hq x
    let _ := finite_singular f fin q
    obtain ⟨z,rfl⟩ := (extend_bijective (Y := X q) F k).surjective x
    induction z using TensorProduct.inductionOn with
    | add _ _ ih ij => simp only [map_add,ih,ij]
    | tmul r y =>
      let p : C(X n,X q) := project (V := K n) (W := K q) (a := a) h
      change toTensor k f fin n (pullback p k (extendTensor F k _ (r ⊗ₜ[F] y))) =
        (pullback p F).baseChange k (toTensor k f fin q (extendTensor F k _ (r ⊗ₜ[F] y)))
      rw [extend_tmul,map_smul,← extend_pull k F,toTensor_tmul,toTensor_tmul,
        LinearMap.baseChange_tmul]

def extendComparison : FiniteComparison (S k) (T.extend k) :=
  (singularTensor k f fin).compose (f.scalar k)

theorem extendComparison_onto
    (onto : ∀ q, Function.Surjective (f.map q (full_neat_pro q))) (q : ℕ) :
    Function.Surjective ((extendComparison k f fin).map q (full_neat_pro q)) :=
  (LinearMap.baseChange_surjective k (onto q)).comp (toTensor k f fin q).surjective

end
end ACSP.Picard.Sim.Ball.DoubleCosets
