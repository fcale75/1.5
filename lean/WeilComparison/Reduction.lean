import Realization
import ACSP.WeilIntegralRestriction

/-! # A single double cover and its reductions -/
namespace ACSP.Sp.Parameter.ClassicalModel
open Matrix IsLocalRing Weil Weil.LatticeTest
noncomputable section
set_option maxHeartbeats 1000000
variable {I P E : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    [NormedField E] [IsUltrametricDist E]
local notation "O" => Hecke.integers E
local notation "k₂" => ResidueField (O)

def actualLift (χ : Multiplicative P →* (O)ˣ)
    (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x)))
    (ω : GroupSp I P →* Test k₂ I P ≃ₗ[k₂] Test k₂ I P) : Prop :=
  ∃ (G : Type) (_ : Group G) (q : G →* GroupSp I P)
    (π : G →* Test E I P ≃ₗ[E] Test E I P) (z : G)
    (σ : G →* LatticeTest (O) (I → P) ≃ₗ[O] LatticeTest (O) (I → P)),
    SignedAction lc q π ∧ DoubleCover q π z ∧ IntegralAction lc q σ ∧
    (∀ b f, residueMap (O) E _ (σ b f) = π b (residueMap (O) E _ f)) ∧
    ∀ b f, ω (q b) (residueMap (O) k₂ _ f) = residueMap (O) k₂ _ (σ b f)

theorem actual_of_realized (χ : Multiplicative P →* (O)ˣ)
    (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x)))
    (ω : GroupSp I P →* Test k₂ I P ≃ₗ[k₂] Test k₂ I P)
    (existsAction : Realized I lc)
    (comparison : ∀ {G : Type} [Group G] (q : G →* GroupSp I P)
      (π : G →* Test E I P ≃ₗ[E] Test E I P), SignedAction lc q π →
      ∃ σ : G →* LatticeTest (O) (I → P) ≃ₗ[O] LatticeTest (O) (I → P),
        IntegralAction lc q σ ∧
        (∀ b f, residueMap (O) E _ (σ b f) = π b (residueMap (O) E _ f)) ∧
        ∀ b f, ω (q b) (residueMap (O) k₂ _ f) = residueMap (O) k₂ _ (σ b f)) :
    actualLift χ lc ω := by
  obtain ⟨G,grp,q,π,z,act,dbl⟩ := existsAction
  obtain ⟨σ,int,h,r⟩ := comparison q π act
  exact ⟨G,grp,q,π,z,σ,act,dbl,int,h,r⟩

end
end ACSP.Sp.Parameter.ClassicalModel
#print axioms ACSP.Sp.Parameter.ClassicalModel.actual_of_realized
