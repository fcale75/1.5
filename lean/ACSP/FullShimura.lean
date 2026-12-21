import ACSP.ProductBettiComparison
import ACSP.FixedShimura

/-! # Generic localized vanishing for the split unitary similitude group -/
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


def fullTowerVanishing (P : SpectralData t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    (DoubleCosets.cohomology (diagonalAway t H)
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D k).vanishes P

theorem fullTowerVanishing.compared {P : SpectralData t I k} {τ : I → E →+* ℚ_[t]}
    {Y : Domain (GU H)} (van : fullTowerVanishing t H P τ Y) :
    comparedAtSmallLevels t H P τ Y := by
  obtain ⟨W,h⟩ := van
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU H) ((awayGroup t H) ⧸ U.toSubgroup) :=
    Cosets.left (diagonalAway t H) U.toSubgroup
  exact DoubleCosets.compared (diagonalAway t H)
    ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup
    (fun _ _ => rfl) P (h U le cp)

end
end ACSP.Picard.Sim.Away.Quadratic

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

/-- The remaining geometric input in terms of the full tower of complex
double quotients. The degree here is one and the coefficients are in
the algebraic closure of the prime field of characteristic ℓ. -/
def FullShimura (c : Fˣ) : Prop :=
  let d : Fin 3 → Fˣ := ![c,1,1]
  (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
    σ (d 0).val < 0 → (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    Polarized (diagonalForm a d) →
    Sim.Geometric.PELFunctor a d →
    Sim.Geometric.ReducedSimple a d →
    Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
    ∀ L : RealStructures a d, HodgeConditions d L →
    1 < Module.finrank ℂ (positiveTangent d L) →
    ∀ Y : Sim.Domain (Sim.GU (diagonalForm a d)), RealizesClass d L Y →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    ∃ (P : Sim.SpectralData t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ))),
      Sim.Away.Quadratic.fullTowerVanishing t (diagonalForm a d) P τ Y


variable {a σ} {c : Fˣ}

omit [IsTotallyReal F] in
theorem FullShimura.fixed (h : FullShimura a σ c) : FixedShimura a σ c := by
  intro ha cm neg pos other pol pel reduced simple L hd dim Y hy ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple L hd dim Y hy ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split self integral
  obtain ⟨P,van⟩ := hb t gt large ne st τ ex cov split self integral
  exact ⟨P,Sim.Away.Quadratic.fullTowerVanishing.compared t _ van⟩

end
end ACSP.Picard
