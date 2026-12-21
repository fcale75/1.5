import ACSP.BettiHecke
import Mathlib.Algebra.AlgebraicCard

/-! # Only countably many Hecke operators occur at any one level -/
namespace ACSP.Picard.Sim.Ball
open Topology TopologicalSpace CosetInduction
noncomputable section

theorem countable_algebraic (F k : Type) [Field F] [Finite F] [Field k] [Algebra F k]
    [Algebra.IsAlgebraic F k] : Countable k :=
  Set.countable_univ_iff.mp ((Algebraic.countable F k).mono
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x))

variable {t : ℕ} [Fact t.Prime] {I k : Type} [Fintype I] [Field k]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {S : PullSystem t I k A}
local notation "G" => GroupAt ℚ_[t] I

theorem countable_cosets (q : ℕ) : Countable (G ⧸ fullLevel t I q) := by
  have : SecondCountableTopology ℚ_[t]ˣ := Units.isEmbedding_val₀.isInducing.secondCountableTopology
  have : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℚ_[t]) :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℚ_[t]))
  have : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℚ_[t])ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (GL (Fin 3) ℚ_[t]) :=
    Units.isClosedEmbedding_embedProduct.isEmbedding.secondCountableTopology
  have : SeparableSpace (G ⧸ fullLevel t I q) := (QuotientGroup.isQuotientMap_mk _).separableSpace
  have : DiscreteTopology (G ⧸ fullLevel t I q) := QuotientGroup.discreteTopology (full_open q)
  exact separableSpace_iff_countable.mp inferInstance

attribute [local instance] SpectralData.ringZ
theorem PullSystem.Descent.countable_action [Countable k] (d : S.Descent)
    (P : SpectralData t I k) (q : ℕ) : (Set.range (d.levelAct P q)).Countable := by
  classical
  let K := fullLevel t I q
  have : Countable (G ⧸ K) := countable_cosets q
  let c := coefficients K P.center (full_open q)
  let U := Set.range c
  choose z hz using fun u : U => u.property
  apply (Set.countable_range (fun u : U => d.levelAct P q (z u))).mono
  rintro _ ⟨w,rfl⟩
  let u : U := ⟨c w,w,rfl⟩
  refine ⟨u,?_⟩
  apply LinearMap.ext
  intro x
  apply d.inj q
  have fix : ∀ g ∈ K, S.rep g (S.inc q x) = S.inc q x := fun g hg => S.fixed hg x
  rw [d.inc_act,d.inc_act,fixed_action K (full_open q) P.center S.rep S.smooth _ fix,
    fixed_action K (full_open q) P.center S.rep S.smooth _ fix]
  exact congrArg _ (show c (z u) = c w from hz u)

end
end ACSP.Picard.Sim.Ball
