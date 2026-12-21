import ACSP.FiniteSurfaceVanishing
import ACSP.PicardSurfaceSupport

/-! # The surface input for Theorem B with localization at finite level -/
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
variable [Fintype I] [Field k]

variable (K : Type) [Field K] [Algebra K k]

open DoubleCosets
def finiteSupportComparison {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)]
    [∀ U, Module K (A U)] (S : LocalTower t I K A) (P : InductionSupport t I k) : Prop :=
  ∃ (B : LocalLevel t I → Type) (_ : ∀ V, AddCommGroup (B V)) (_ : ∀ V, Module K (B V))
    (T : LocalTower t I K B),
    Nonempty (FiniteComparison S.restriction T.restriction) ∧ (T.extend k).finiteSurfaceVanishing P

def finiteSupportAtSmallLevels (P : InductionSupport t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    finiteSupportComparison t K (DoubleCosets.cohomology (diagonalAway t H)
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D K) P

set_option maxHeartbeats 1800000 in
theorem finiteSupportAtSmallLevels.support
    {P : InductionSupport t I k} {τ : I → E →+* ℚ_[t]} {Y : Domain (GU H)}
    (h : finiteSupportAtSmallLevels t H K P τ Y) :
    supportAtSmallLevels t H K P τ Y := by
  obtain ⟨W,v⟩ := h
  refine ⟨W,fun U le cp => ?_⟩
  obtain ⟨B,ad,mo,T,f,van⟩ := v U le cp
  exact ⟨B,ad,mo,T,f,LocalTower.finiteSurfaceVanishing.tower _ P van⟩

end
end ACSP.Picard.Sim.Away.Quadratic

namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E

open Sim.PEL


def FiniteSurfaceSupport (c : Fˣ) : Prop :=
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
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.IntegralTower d st τ →
    ∃ P : Sim.InductionSupport t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)),
      Sim.Away.Quadratic.finiteSupportAtSmallLevels t (diagonalForm a d) (ZMod ℓ)
        P τ Y

open Sim Shear
variable {a σ} {c : Fˣ}

set_option maxHeartbeats 2200000 in
theorem FiniteSurfaceSupport.support (h : FiniteSurfaceSupport a σ c) :
    SurfaceSupport a σ c := by
  intro ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov integral
  obtain ⟨P,v⟩ := hb t gt large ne st τ ex cov integral
  exact ⟨P,Sim.Away.Quadratic.finiteSupportAtSmallLevels.support t _ (ZMod ℓ) v⟩

end
end ACSP.Picard
