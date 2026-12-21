import ACSP.FullShimura
import ACSP.NormalizedComparison

/-! # The fixed surface with the normalized local comparison

The family of local correspondences depends on the split local group
and the coefficient field. The global input concerns the localization
on the full complex tower in degree one for a surface of dimension two.
-/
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


set_option maxHeartbeats 900000

structure Correspondences (F : Type) [Field F] [NumberField F] where
  atPrime : ∀ (ℓ t : ℕ) [Fact ℓ.Prime] [Fact t.Prime], ℓ ≠ t →
    Sim.LocalComparison t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ))

theorem distinct_coefficients {ℓ t : ℕ} [Fact ℓ.Prime] [Fact t.Prime] (ne : ℓ ≠ t) :
    (t : AlgebraicClosure (ZMod ℓ)) ≠ 0 := by
  intro eq
  exact ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) (Fact.out : t.Prime)).mp
    ((CharP.cast_eq_zero_iff _ ℓ t).mp eq))

def SurfaceVanishingFor (P : Correspondences F) (c : Fˣ) : Prop :=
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
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ∀ ne : ℓ ≠ t, ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    Sim.Away.Quadratic.fullTowerVanishing t (diagonalForm a d)
      ((P.atPrime ℓ t ne).spectral (distinct_coefficients ne)) τ Y

variable {a σ} {c : Fˣ} {P : Correspondences F}

theorem SurfaceVanishingFor.full (h : SurfaceVanishingFor a σ P c) : FullShimura a σ c := by
  let d : Fin 3 → Fˣ := ![c,1,1]
  intro ha cm neg pos other pol pel reduced simple L hd _ Y hy ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple L hd
    (positive_dimension ha d L σ neg pos other) Y hy ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split self integral
  exact ⟨(P.atPrime ℓ t ne).spectral (distinct_coefficients ne),
    hb t gt large ne st τ ex cov split self integral⟩

end
end ACSP.Picard
