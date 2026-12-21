import ACSP.LocalIntegralMap
import ACSP.PrimeConjugation

/-! # Restriction of inertia under a continuous embedding of local fields -/
namespace ACSP.LocalIndex
open LocalInertia FiniteIdeles
noncomputable section
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
variable {K M : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
    [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
local notation "Ω" => AlgebraicClosure K
local notation "T" => AlgebraicClosure M

theorem restrict_inertia (f : K →+* M) (ct : Continuous f)
    (i : Ω →+* T) (base : ∀ x, i (algebraMap K Ω x) = algebraMap M T (f x))
    (g : Gal(T/M)) :
    ∃ h : Gal(Ω/K), (g ∈ inertia M → h ∈ inertia K) ∧ ∀ x, i (h x) = g (i x) := by
  have cont : Continuous (i.comp (algebraMap K Ω)) := by
    let _ : NormedAlgebra M T := spectralNorm.normedAlgebra M T
    change Continuous (fun x => i (algebraMap K Ω x))
    simp only [base]
    exact (continuous_algebraMap M T).comp ct
  obtain ⟨h,act⟩ := Progression.conjugate (F := K) i (g.toRingEquiv.toRingHom.comp i) (by
    intro x
    change g (i _) = i _
    rw [base,g.commutes])
  refine ⟨h,?_,act⟩
  intro hg x hx
  apply reflect_small i cont
  rw [map_sub,act]
  exact hg _ (integral_image i cont x hx)

end
end ACSP.LocalIndex
