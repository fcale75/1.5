import ACSP.QuadraticArtin
import ACSP.LocalWeilWild

/-! # The positive ramification terms in the conductor

A finite Galois extension over which wild inertia acts trivially suffices.
The summands use the lower numbering on this extension. Only vanishing
in the tame case is used, so independence of the extension is unnecessary. -/
namespace ACSP.LocalInertia
open Matrix
attribute [local instance] closureNorm ultra
noncomputable section
variable {K k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Field k]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
variable (E : IntermediateField K (AlgebraicClosure K)) (π : AlgebraicClosure K)
    (τ : Gal(AlgebraicClosure K/K) →* GL (Fin 2) k)

/-- The lower group of index i+1, described on lifts in wild inertia. -/
def lowerWild (i : ℕ) : Set (G) :=
  {g | g ∈ wild K ∧ ∀ x ∈ E, ‖x‖ ≤ 1 → ‖g x - x‖ ≤ ‖π‖^(i+2)}

def restrictions (S : Set (G)) : ℕ :=
  ((fun g : G => fun x : E => g x.val) '' S).ncard

def fixedColumns (S : Set (G)) : Submodule k (Fin 2 → k) where
  carrier := {x | ∀ g ∈ S, (τ g).val *ᵥ x = x}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy g hg => by rw [Matrix.mulVec_add,hx g hg,hy g hg]
  smul_mem' := fun c x hx g hg => by rw [Matrix.mulVec_smul,hx g hg]

def swanSum (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, restrictions E (lowerWild E π i) *
    (2 - Module.finrank k (fixedColumns τ (lowerWild E π i)))

/-- Witnesses for the finite sum defining the Swan conductor. The last
condition on the filtration allows us to stop the sum after m terms. -/
def Swan (s : ℕ) : Prop :=
  ∃ (E : IntermediateField K Ω) (π : Ω) (m : ℕ),
    FiniteDimensional K E ∧ IsGalois K E ∧
    π ∈ E ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ (∀ x ∈ E, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖) ∧
    (∀ g ∈ wild K, (∀ x ∈ E, g x = x) → τ g = 1) ∧
    (∀ g ∈ lowerWild E π m, ∀ x ∈ E, g x = x) ∧
    0 < restrictions E (inertia K) ∧
    restrictions E (inertia K) * s = swanSum E π τ m

theorem swanSum_zero (h : wild K ≤ τ.ker) (m : ℕ) :
    swanSum E π τ m = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have all : fixedColumns τ (lowerWild E π i) = ⊤ := by
    apply top_unique
    intro x _ g hg
    rw [MonoidHom.mem_ker.mp (h hg.1),Units.val_one,Matrix.one_mulVec]
  rw [all,finrank_top,Module.finrank_pi,Fintype.card_fin,tsub_self,mul_zero]

theorem Swan.zero {s : ℕ} (w : Swan τ s) (h : wild K ≤ τ.ker) : s = 0 := by
  obtain ⟨E,π,m,_,_,_,_,_,_,_,_,pos,eq⟩ := w
  rw [swanSum_zero E π τ h] at eq
  exact (Nat.mul_eq_zero.mp eq).resolve_left pos.ne'

end
end ACSP.LocalInertia
