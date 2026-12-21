import ACSP.LocalizedShimura
import ACSP.ToralLocalization

/-! # Comparing with the geometric cohomology of the Shimura tower

The external data consist of the geometric tower, comparison at neat
principal levels over the prime field, and Hamann–Lee vanishing on the
geometric tower after extension to the algebraic closure.
-/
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
def receivesComparison {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)]
    [∀ U, Module K (A U)] (S : LocalTower t I K A) (P : SpectralData t I k) : Prop :=
  ∃ (B : LocalLevel t I → Type) (_ : ∀ V, AddCommGroup (B V)) (_ : ∀ V, Module K (B V))
    (T : LocalTower t I K B),
    Nonempty (FiniteComparison S.restriction T.restriction) ∧ (T.extend k).toralVanishing P

theorem receivesComparison.vanishes [Finite K] [Algebra.IsAlgebraic K k]
    {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module K (A U)]
    (S : LocalTower t I K A) (P : SpectralData t I k)
    (h : receivesComparison t K S P) : (S.extend k).vanishes P := by
  obtain ⟨B,ad,mo,T,⟨f⟩,van⟩ := h
  exact LocalTower.comparison_vanishing P (S := S) (T := T) f van

def geometricComparison (P : SpectralData t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    receivesComparison t K (DoubleCosets.cohomology (diagonalAway t H)
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D K) P

set_option maxHeartbeats 1400000 in
theorem geometricComparison.localized [Finite K] [Algebra.IsAlgebraic K k]
    {P : SpectralData t I k} {τ : I → E →+* ℚ_[t]} {Y : Domain (GU H)}
    (h : geometricComparison t H K P τ Y) : localizedAtSmallLevels t H K P τ Y := by
  obtain ⟨W,v⟩ := h
  refine ⟨W,fun U le cp => ?_⟩
  exact receivesComparison.vanishes t K _ P (v U le cp)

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


def SurfaceComparison (c : Fˣ) : Prop :=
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
      Sim.Away.Quadratic.geometricComparison t (diagonalForm a d) (ZMod ℓ)
        (P.spectral (distinct_coefficients ne)) τ Y

variable {a σ} {c : Fˣ}

set_option maxHeartbeats 1400000 in
omit [IsTotallyReal F] in
theorem SurfaceComparison.localized (h : SurfaceComparison a σ c) : LocalizedShimura a σ c := by
  intro ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov integral
  obtain ⟨P,cmp⟩ := hb t gt large ne st τ ex cov integral
  exact ⟨P,Sim.Away.Quadratic.geometricComparison.localized t _ (ZMod ℓ) cmp⟩

theorem SurfaceComparison.descent (h : SurfaceComparison a σ c) (arith : IntegralArithmetic a c) :
    DescentShimura a σ c :=
  h.localized.descent arith

end
end ACSP.Picard
