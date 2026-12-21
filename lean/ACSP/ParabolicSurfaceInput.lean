import ACSP.GeometricPicardLevels
import ACSP.HeckeIdealSeparation

/-! # Supplying the surface hypothesis of odd_hecke_ideals

Use the split local spectral centres in geometric conventions. For
each pair of primes the local data are fixed independently of the
level, the domain and the hermitian form. The remaining geometric
hypothesis is the finite-level vanishing on ordinary cohomology. -/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E

open Sim.PEL



variable {a σ} {c : Fˣ}

omit [IsTotallyReal F] in
theorem HeckeIdealSurface.of_geometric
    (P : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ) [Fact t.Prime], 3 < t → ℓ ≠ t →
      Sim.ParabolicCenter t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)))
    (van :
      let d : Fin 3 → Fˣ := ![c,1,1]
      (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
        σ (d 0).val < 0 → (∀ i, i ≠ 0 → 0 < σ (d i).val) →
        (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
        Polarized (diagonalForm a d) →
        Sim.Geometric.PELFunctor a d →
        Sim.Geometric.ReducedSimple a d →
        Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
        ∀ L : RealStructures a d, HodgeConditions d L →
        Module.finrank ℂ (positiveTangent d L) = 2 →
        ∀ Y : Sim.Domain (Sim.GU (diagonalForm a d)), RealizesClass d L Y →
        ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
        ∀ (t : ℕ) [Fact t.Prime], b < t → ∀ large : 3 < t, ∀ ne : ℓ ≠ t, ∀ st : SplitAt E t,
        ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
        (∀ i (x : F), τ i (algebraMap F E x) = i x) →
        Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
        Sim.Geometric.HasSelfDualBasis a d t →
        Sim.Geometric.GlobalIntegralModel d st →
        Sim.Away.Quadratic.geometricAtLevels t (diagonalForm a d) (P ℓ t large ne) τ Y) :
    HeckeIdealSurface a σ c := by
  intro ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ hl
  obtain ⟨b,hb⟩ := van ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split self integral
  exact ⟨(P ℓ t large ne).wild,(Sim.Away.Quadratic.geometricAtLevels_iff t _ _ _ _).mp
    (hb t gt large ne st τ ex cov split self integral)⟩

end
end ACSP.Picard
