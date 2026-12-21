import ACSP.SurfaceClassNumber

/-! # Separating arithmetic finiteness from localized vanishing on the Picard surface -/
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


variable (K : Type) [Field K] [Algebra K k]


open DoubleCosets
def localizedAtSmallLevels (P : SpectralData t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    ((DoubleCosets.cohomology (diagonalAway t H)
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D K).extend k).vanishes P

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


def LocalizedShimura (c : Fˣ) : Prop :=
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
    Sim.Covers τ → Sim.Geometric.IntegralTower d st τ →
    ∃ P : Sim.LocalComparison t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)),
      Sim.Away.Quadratic.localizedAtSmallLevels t (diagonalForm a d) (ZMod ℓ)
        (P.spectral (distinct_coefficients ne)) τ Y

open Sim Shear

/-- The arithmetic hypotheses do not involve the coefficient prime, the
spectral parameters or the analytic realization of the domain. -/
structure IntegralArithmetic (c : Fˣ) : Prop where
  generators : Group.FG (integralSpecial (diagonalForm a ![c,1,1]))
  classes : ∀ (t : ℕ) [Fact t.Prime], 3 < t → ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Covers τ → Sim.Geometric.IntegralTower ![c,1,1] st τ →
    Sim.Away.Quadratic.classNumber t (diagonalForm a ![c,1,1]) τ

variable {a σ} {c : Fˣ}

set_option maxHeartbeats 2600000 in
theorem LocalizedShimura.descent (h : LocalizedShimura a σ c)
    (arith : IntegralArithmetic a c) : DescentShimura a σ c := by
  let d : Fin 3 → Fˣ := ![c,1,1]
  intro ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov integral
  obtain ⟨P,van⟩ := hb t gt large ne st τ ex cov integral
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  have : Nonempty (F →ₐ[ℚ] ℚ_[t]) := Fintype.card_pos_iff.mp
    (by rw [hf.count]; exact Module.finrank_pos)
  exact ⟨P,Sim.Away.Quadratic.classNumber.arithmetic t
    (A := GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)) ha cov arith.generators
    (arith.classes t large st τ ex cov integral),van⟩

end
end ACSP.Picard
