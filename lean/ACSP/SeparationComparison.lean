import ACSP.PrincipalExclusion
import ACSP.NoPrincipalCoefficient

/-! # Passing from finite relations to the comparison used for components -/
namespace ACSP.Picard.Sim.Ball.PullSystem
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    (S : PullSystem t I k B)

theorem principal_exclusion (h : S.separatesDistinct) : PrincipalExclusion S.rep := by
  intro X _ _ σ sm f inj eq q
  refine ⟨sm,?_⟩
  intro x Q A dist
  have nc : NoCoefficient S.rep A.χ := (coefficient_iff S A.χ).mp (h q A.χ A.lc dist)
  exact noCoefficient_excludes σ (restrict_noCoefficient S.rep nc f inj eq)
    sm x Q A rfl

end
end ACSP.Picard.Sim.Ball.PullSystem
