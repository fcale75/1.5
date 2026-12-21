import ACSP.PicardCoverComparison
import ACSP.SurfaceSpectralIdeal
import ACSP.LevelTraceExtension

/-! # The finite-level ordinary H¹ input of the Picard surface argument -/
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

def spectralAtLevels (ℓ : ℕ) [Fact ℓ.Prime] [Algebra (ZMod ℓ) k] : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
      ∃ (X : ℕ → Type) (_ : ∀ q, TopologicalSpace (X q))
        (u : Uniformization (diagonalAway t H)
          ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D X)
        (A : ∀ q, CoverGroups (X q))
        (B : LocalLevel t I → Type) (_ : ∀ q, AddCommGroup (B q)) (_ : ∀ q, Module (ZMod ℓ) (B q))
        (T : LocalTower t I (ZMod ℓ) B) (tr : LevelTrace T),
        (∀ q, finiteComponentsFG (X q)) ∧ Nonempty (CoverMonodromy u A T.restriction) ∧
        (tr.extend k).surfaceVanishing P

set_option maxHeartbeats 2100000 in
theorem ordinaryAtLevels.of_spectralH1 (tk : (t:k) ≠ 0)
    (h : spectralAtLevels t H P τ Y ℓ) :
    ordinaryAtLevels t H P τ Y (ZMod ℓ) := by
  apply ordinaryAtLevels.of_monodromy
  obtain ⟨W,h⟩ := h
  refine ⟨W,?_⟩
  intro U le cp
  obtain ⟨X,top,u,A,B,add,modB,T,tr,fin,mon,van⟩ := h U le cp
  refine ⟨X,top,u,A,_,_,_,T.restriction,fin,mon,?_⟩
  intro d
  exact LevelTrace.surfaceVanishing.above (tr.extend k) P d tk van

end
end ACSP.Picard.Sim.Away.Quadratic
