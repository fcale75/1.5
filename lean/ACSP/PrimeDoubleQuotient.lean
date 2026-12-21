import ACSP.PrimeSurfaceTower
import ACSP.ProductBettiComparison

/-! # Finite comparison on the double quotients, with vanishing on the full tower -/
namespace ACSP.Picard.Sim.Ball
open Singular
open scoped TensorProduct
noncomputable section
variable {I F : Type} [Field F] {t : ℕ} [Fact t.Prime]
    {B : LocalLevel t I → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module F (B q)]
    (k : Type) [Field k] [Algebra F k]

def LocalTower.extend (T : LocalTower t I F B) :
    LocalTower t I k (fun q => k ⊗[F] B q) where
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


variable {A C : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module F (A q)]
    [∀ q, AddCommGroup (C q)] [∀ q, Module F (C q)]
    {S : PullSystem t I F A} {T : PullSystem t I F C}
    {J : ℕ → Type} [∀ q, AddCommGroup (J q)] [∀ q, Module F (J q)]
    {U : PullSystem t I F J}

def FiniteComparison.compose (f : FiniteComparison S T) (g : FiniteComparison T U) :
    FiniteComparison S U where
  map q h := (g.map q h).comp (f.map q h)
  injective q h := (g.injective q h).comp (f.injective q h)
  natural h hn hq x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,f.natural,g.natural]

namespace DoubleCosets
variable {Γ R : Type} [Group Γ] [Group R] [Fintype I]
    (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (V : Subgroup R)
    (D : Type) [TopologicalSpace D] [MulAction Γ D]

/-- B represents the cohomology with finite coefficients. Comparison and
finiteness are required only at neat principal levels. Vanishing refers
to the full tower after extension of scalars. -/
def primeComparison (F : Type) [Field F] [Algebra F k] (P : SpectralData t I k) : Prop :=
  ∃ (B : LocalLevel t I → Type) (_ : ∀ W, AddCommGroup (B W)) (_ : ∀ W, Module F (B W))
    (T : LocalTower t I F B),
    (∀ q, NeatProLevel (fullLevel t I q) → Finite (B (LocalLevel.principal t I q))) ∧
    Nonempty (FiniteComparison (cohomology δ τ V D F).restriction T.restriction) ∧
    (T.extend k).vanishes P

variable [MulAction Γ (R ⧸ V)] (act : ∀ γ r, γ • (QuotientGroup.mk r : R ⧸ V) =
    QuotientGroup.mk (δ γ * r))

include act in
theorem primeComparison.compared (P : SpectralData t I k)
    (h : primeComparison k δ τ V D F P) :
    Away.Quadratic.compared t (Copies.cohomology τ (R ⧸ V) D k) P := by
  obtain ⟨B,ad,mo,T,fin,⟨g⟩,van⟩ := h
  let f := (comparison δ τ V act D F).compose g
  exact (T.extend k).compared P (f.extendTower k fin) van

end DoubleCosets
end
end ACSP.Picard.Sim.Ball
