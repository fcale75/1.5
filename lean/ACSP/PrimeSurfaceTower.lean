import ACSP.SingularCoefficients
import ACSP.NeatFiniteComparison

/-! # Extending a finite-coefficient comparison to the whole tower -/
namespace ACSP.Picard.Sim.Ball
open Singular
open scoped TensorProduct
noncomputable section
variable {I F : Type} [Field F] {t : ℕ} [Fact t.Prime]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module F (B q)]
    (k : Type) [Field k] [Algebra F k]

def PullSystem.extend (T : PullSystem t I F B) :
    PullSystem t I k (fun q => k ⊗[F] B q) where
  pull h := (T.pull h).baseChange k
  fix := by
    intro q a h ha x
    induction x using TensorProduct.inductionOn with
    | tmul r y => rw [LinearMap.baseChange_tmul,T.fix h ha]
    | add _ _ ih ij => rw [map_add,ih,ij]
  comp := by
    intro q n m a b c h j p e x
    induction x using TensorProduct.inductionOn with
    | tmul r y => simp only [LinearMap.baseChange_tmul,T.comp h j p e]
    | add _ _ ih ij => rw [map_add,map_add,map_add,ih,ij]

theorem baseChange_embedding {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module F M] [Module F N] (u : M →ₗ[F] N) (hu : Function.Injective u) :
    Function.Injective (u.baseChange k) := by
  obtain ⟨v,h⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  apply Function.LeftInverse.injective (g := v.baseChange k)
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    exact congrArg (fun z => r ⊗ₜ[F] z) (LinearMap.congr_fun h y)
  | add _ _ ih ij => rw [map_add,map_add,ih,ij]

variable {Γ X D : Type} [Group Γ] {τ : Γ →* GroupAt ℚ_[t] I}
    [MulAction Γ X] [TopologicalSpace D] [MulAction Γ D]
    {T : PullSystem t I F B}
    (f : FiniteComparison (Copies.cohomology τ X D F) T)
    (fin : ∀ q, NeatProLevel (fullLevel t I q) → Finite (B q))

include f fin in
theorem FiniteComparison.finiteSource (q : ℕ) (h : NeatProLevel (fullLevel t I q)) :
    Finite (H1 (Base τ X D q) F) := by
  let := fin q h
  exact Finite.of_injective _ (f.injective q h)

def FiniteComparison.extendMap (q : ℕ) (h : NeatProLevel (fullLevel t I q)) :
    H1 (Base τ X D q) k →ₗ[k] k ⊗[F] B q :=
  let := f.finiteSource fin q h
  ((f.map q h).baseChange k).comp (scalarExtension F k (Base τ X D q)).symm.toLinearMap

theorem FiniteComparison.extendMap_tmul (q : ℕ) (h : NeatProLevel (fullLevel t I q))
    (r : k) (x : H1 (Base τ X D q) F) :
    f.extendMap k fin q h (r • extendClass k F _ x) = r ⊗ₜ[F] f.map q h x := by
  let := f.finiteSource fin q h
  let e := scalarExtension F k (Base τ X D q)
  change (f.map q h).baseChange k (e.symm (r • extendClass k F _ x)) = _
  rw [show r • extendClass k F _ x = e (r ⊗ₜ[F] x) from (extend_tmul F k r x).symm,
    e.symm_apply_apply,LinearMap.baseChange_tmul]

def FiniteComparison.extendTower :
    FiniteComparison (Copies.cohomology τ X D k) (T.extend k) where
  map := f.extendMap k fin
  injective q h := by
    let := f.finiteSource fin q h
    exact (baseChange_embedding k _ (f.injective q h)).comp
      (scalarExtension F k (Base τ X D q)).symm.injective
  natural := by
    intro n q a h hn hq x
    let := f.finiteSource fin q hq
    obtain ⟨z,rfl⟩ := (extend_bijective (Y := Base τ X D q) F k).surjective x
    induction z using TensorProduct.inductionOn with
    | add _ _ ih ij => simp only [map_add,ih,ij]
    | tmul r y =>
      rw [extend_tmul,map_smul,f.extendMap_tmul k fin q hq r y]
      change f.extendMap k fin n hn (r • pullback h.proj k (extendClass k F _ y)) =
        (T.pull h).baseChange k (r ⊗ₜ[F] f.map q hq y)
      rw [← extend_pull k F,f.extendMap_tmul k fin n hn,LinearMap.baseChange_tmul]
      exact congrArg (fun z => r ⊗ₜ[F] z) (f.natural h hn hq y)

end
end ACSP.Picard.Sim.Ball
