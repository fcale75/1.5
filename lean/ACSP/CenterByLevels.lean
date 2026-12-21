import ACSP.HeckeSmoothCenter

/-! # Smooth actions and compatible systems of principal Hecke operators
determine one another. -/
namespace ACSP.Picard.Sim.Ball.PrincipalHecke
open CosetInduction Filter Topology
noncomputable section
variable {I k Z : Type} [Field k] [CommRing Z] {t : ℕ} [Fact t.Prime]
    (P : PrincipalHecke t I k Z)
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I
local notation "M" q => ((G) ⧸ K q) →₀ k
local notation "π" q => perm (K q) k

local notation "δ" => origin t I k
variable {V : Type} [AddCommGroup V] [Module k V] (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)
    {v : V} {q n : ℕ}
variable [Finite I] (C : SmoothCenter (GroupAt ℚ_[t] I) k Z)

def ofCenter (C : SmoothCenter (GroupAt ℚ_[t] I) k Z) : PrincipalHecke t I k Z where
  op q := specialize (K q) C (full_open q)
  compatible := fun {n q} _ f hf _ z =>
    C.natural (π n) (π q) (smooth _ (full_open n)) (smooth _ (full_open q)) f hf z (δ n)

theorem recovers_action (sm : Smooth ρ) (z : Z) (x : V) :
    (ofCenter C).center.act ρ sm z x = C.act ρ sm z x := by
  obtain ⟨q,hx⟩ := has_level ρ sm x
  exact ((ofCenter C).fixed_value ρ sm z hx).trans
    (fixed_action (K q) (full_open q) C ρ sm z hx).symm

theorem unique_center (D : SmoothCenter (GroupAt ℚ_[t] I) k Z)
    (e : ∀ q z, specialize (K q) C (full_open q) z = specialize (K q) D (full_open q) z) :
    C = D := by
  have eq : @C.act = @D.act := by
    funext X _ _ σ sm
    apply RingHom.ext
    intro z
    apply LinearMap.ext
    intro x
    obtain ⟨q,hx⟩ := has_level σ sm x
    rw [fixed_action (K q) (full_open q) C σ sm z hx,
      fixed_action (K q) (full_open q) D σ sm z hx,coefficients,coefficients,e]
  cases C
  cases D
  congr

set_option maxHeartbeats 900000 in
def correspondence : PrincipalHecke t I k Z ≃ SmoothCenter (G) k Z where
  toFun := fun A => A.center
  invFun := fun C => ofCenter C
  left_inv := by
    intro A
    have e : (ofCenter A.center).op = A.op := by
      funext q
      apply RingHom.ext
      exact A.recovers_op q
    change ofCenter A.center = A
    generalize ofCenter A.center = B at e ⊢
    cases A
    cases B
    congr
  right_inv := fun A => unique_center (ofCenter A).center A (fun q z => (ofCenter A).recovers_op q z)

end
end ACSP.Picard.Sim.Ball.PrincipalHecke
