import ACSP.WhittakerNeighborhood
import ACSP.WhittakerScaling

/-! # Multiplicity one for Whittaker functionals on GL₂ -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist Topology Filter Gelfand
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {P : Type} [NontriviallyNormedField P] [IsUltrametricDist P]
local notation "G" => GL (Fin 2) P
local notation "M" => Matrix (Fin 2) (Fin 2) P
variable {r : Pˣ}

open Weil Picard
variable {ψ : P →+ Additive ℂˣ} [LocallyCompactSpace (GL (Fin 2) P)]

theorem compact_approximation (integral : ∀ a, ‖a‖ ≤ 1 → ψ a = 0)
    (prim : ∀ a, (∀ t : P, ‖t‖ ≤ 1 → ψ (t*a) = 0) → ‖a‖ ≤ 1) :
    approximation ψ := by
  intro W near
  obtain ⟨r,small,cp,sub⟩ := depth_small near
  refine ⟨depth r small,depthChar integral small,scaleGL r,cp,depth_open small,
    depthChar_lc integral small,⟨depthReversal integral small prim⟩,?_⟩
  intro u
  obtain ⟨a,k,hk,e,h⟩ := scale_factor integral small u
  exact ⟨a,k,sub hk,e,h⟩

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y}
    [TotallyDisconnectedSpace (GL (Fin 2) P)]

theorem whittaker_unique (sm : Smooth τ) (adm : Admissible τ)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (integral : ∀ a, ‖a‖ ≤ 1 → ψ a = 0)
    (prim : ∀ a, (∀ t : P, ‖t‖ ≤ 1 → ψ (t*a) = 0) → ‖a‖ ≤ 1) :
    multiplicityOne τ ψ :=
  (compact_approximation integral prim).unique sm adm ir

end
end ACSP.ClassSet.Kirillov
