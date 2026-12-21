import ACSP.CoverMonodromy
import ACSP.OrdinarySurfaceInput

/-! # The Picard surface comparison via finite covers

Finite-cover comparison and the interpretation of degree one by torsors
give the ordinary cohomology input. Vanishing concerns the supplied
geometric cohomology itself, with coefficients extended after pullback. -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Ball
open scoped Matrix NumberField.AdeleRing
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space
variable (t : ℕ) [Fact t.Prime] (H : Mat (QuadraticAlgebra F a 0))
local notation "G" => awayGroup t H
local notation "M" => full t H
local notation "δ" => diagonalAway t H
variable [Fintype I] [Field k]

variable (P : ParabolicCenter t I k) (τ : I → QuadraticAlgebra F a 0 →+* ℚ_[t]) (Y : Domain (GU H))


open DoubleCosets Singular
variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (ZMod ℓ) k]

set_option maxHeartbeats 2100000 in
theorem ordinaryAtLevels.of_monodromy
    (h : ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
      ∃ (X : ℕ → Type) (_ : ∀ q, TopologicalSpace (X q))
        (u : Uniformization (diagonalAway t H)
          ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D X)
        (A : ∀ q, CoverGroups (X q))
        (B : ℕ → Type) (_ : ∀ q, AddCommGroup (B q)) (_ : ∀ q, Module (ZMod ℓ) (B q))
        (T : PullSystem t I (ZMod ℓ) B),
        (∀ q, finiteComponentsFG (X q)) ∧ Nonempty (CoverMonodromy u A T) ∧
        ∀ d : (T.extend k).Descent, d.convolutionVanishing P) :
    ordinaryAtLevels t H P τ Y (ZMod ℓ) := by
  obtain ⟨W,h⟩ := h
  refine ⟨W,?_⟩
  intro U le cp
  obtain ⟨X,top,u,A,B,add,modB,T,fin,⟨mon⟩,van⟩ := h U le cp
  exact ⟨mon.ordinary fin,van⟩

end
end ACSP.Picard.Sim.Away.Quadratic
