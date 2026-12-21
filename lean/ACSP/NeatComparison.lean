import ACSP.NeatProLevels
import ACSP.BettiHecke

/-! # Comparing pullbacks on neat levels with a smooth representation -/
namespace ACSP.Picard.Sim.Ball
open Filter CosetInduction
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {S : PullSystem t I k A} {V : Type} [AddCommGroup V] [Module k V]
    {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V}
attribute [local instance] SpectralData.ringZ
local notation "G" => GroupAt ℚ_[t] I

/-- Only ordinary pullbacks must be compared. No action of the spectral
centre on finite-level cohomology is part of this comparison. -/
structure NeatComparison (S : PullSystem t I k A) (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V) where
  compare : ∀ q, NeatProLevel (fullLevel t I q) → A q →ₗ[k] V
  injective : ∀ q h, Function.Injective (compare q h)
  natural : ∀ {n q : ℕ} {a : GroupAt ℚ_[t] I} (h : Admits n q a) hn hq x,
    compare n hn (S.pull h x) = ρ a (compare q hq x)

namespace NeatComparison
variable (C : NeatComparison S ρ) (P : SpectralData t I k) (sm : Smooth ρ)
    (q : ℕ)
local notation "K" => fullLevel t I q
local notation "w" => coefficients (K) P.center (full_open q)

def image (x : A q) := C.compare q (full_neat_pro q) x

theorem fixed (x : A q) (a : G) (ha : a ∈ K) : ρ a (C.image q x) = C.image q x := by
  have h : Admits q q a := fun _ hg => (K).mul_mem ((K).mul_mem ((K).inv_mem ha) hg) ha
  rw [image,← C.natural h (full_neat_pro q),S.fix h ha]

include sm in
theorem pullbacks (x : A q) (z : P.Z) (kill : P.center.act ρ sm z (C.image q x) = 0) :
    PullSystem.Descent.killedByPullbacks S P q z x := by
  have common : ∀ᶠ n in atTop, ∀ i : (w z).support, Admits n q i.val.out :=
    eventually_all.mpr fun i => Admits.deep q i.val.out
  obtain ⟨n,h⟩ := common.exists
  refine ⟨n,h,C.injective n (full_neat_pro n) ?_⟩
  rw [map_sum,map_zero,← kill]
  symm
  rw [finite_formula (K) (full_open q) P.center ρ sm z
    (C.fixed q x) (fun i => i.out) (fun i => QuotientGroup.out_eq' i),← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  exact ((map_smul _ _ _).trans (congrArg ((w z i.val) • ·)
    (C.natural (h i) (full_neat_pro n) (full_neat_pro q) x))).symm

end NeatComparison

end
end ACSP.Picard.Sim.Ball

