import ACSP.InertialCenter
import ACSP.NormalizedSurfaceInput

/-! # The surface with local compatibility on inertia

The external vanishing is localization at a maximal ideal in ordinary
degree one on the complex quotient. The local parameter is only
compared on inertia of the auxiliary split prime. -/
namespace ACSP.Picard.Sim
open Ball LocalInertia
noncomputable section
attribute [local instance] InertialCenter.ringZ
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    (P : InertialCenter t I k) (S : PullSystem t I k A)

def InertialCenter.belowMiddle : Prop :=
  let _ : Module P.Z S.Limit := Module.compHom S.Limit (P.center.act S.rep S.smooth)
  ∀ φ : weil t →* GroupAt k I, IsLocallyConstant φ → (Set.range φ).Finite →
    semisimpleParameter φ → (∃ w : weil t, w.val.2 = 1 ∧ φ w ≠ 1) →
    (∃ η : Torus ℚ_[t] I →* kˣ, GenericRegular η ∧ φ = toralImage η) →
    ∀ m : Ideal P.Z, ∀ [_hm : m.IsMaximal], m = RingHom.ker (P.eval φ) →
      Subsingleton (LocalizedModule m.primeCompl S.Limit)

theorem InertialCenter.vanishing [IsAlgClosed k] (F : Type) [Field F] [Finite F]
    [Algebra F k] [Algebra.IsAlgebraic F k] (ne : (t:k) ≠ 0) (h : P.belowMiddle S) :
    (P.toral ne).vanishes S := by
  let _ : Module P.Z S.Limit := Module.compHom S.Limit (P.center.act S.rep S.smooth)
  intro η gen wild
  let ev := P.eval (toralImage η)
  have : (RingHom.ker ev).IsMaximal := evaluation_maximal F ev
  have v := h (toralImage η) (toral_locally_constant gen.1) (finite_toral_image F gen.1)
    (toral_semisimple η) (toral_ramified wild) ⟨η,gen,rfl⟩ (RingHom.ker ev) rfl
  change Subsingleton (LocalizedModule (denominators ev) S.Limit)
  rw [spectral_denominators ev]
  exact v

end
end ACSP.Picard.Sim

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

def inertialLocalized (P : InertialCenter t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
    P.belowMiddle (Copies.cohomology
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) ((G) ⧸ U.toSubgroup) Y.D k)

theorem inertialLocalized.toral [IsAlgClosed k] (K : Type) [Field K] [Finite K]
    [Algebra K k] [Algebra.IsAlgebraic K k] {P : InertialCenter t I k} (ne : (t:k) ≠ 0)
    {τ : I → E →+* ℚ_[t]} {Y : Domain (GU H)} (h : inertialLocalized t H P τ Y) :
    toralLocalized t H (P.toral ne) τ Y := by
  obtain ⟨W,van⟩ := h
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
  exact P.vanishing _ K ne (van U le cp)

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

def InertialSurface (c : Fˣ) : Prop :=
  let d : Fin 3 → Fˣ := ![c,1,1]
  (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
    σ (d 0).val < 0 → (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    Polarized (diagonalForm a d) →
    Sim.Geometric.PELFunctor a d →
    Sim.Geometric.ReducedSimple a d →
    Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
    1 < Module.finrank ℂ (Variations d (Module.finBasis ℚ F)) →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    ∃ (P : Sim.InertialCenter t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)))
      (Y : Sim.Domain (Sim.GU (diagonalForm a d))), Realizes d Y ∧
      Sim.Away.Quadratic.inertialLocalized t (diagonalForm a d) P τ Y

variable {a σ} {c : Fˣ}

theorem InertialSurface.toral (h : InertialSurface a σ c) : FixedToralVanishing a σ c := by
  intro ha cm neg pos other pol pel reduced simple dim ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple dim ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split self integral
  obtain ⟨P,Y,hy,v⟩ := hb t gt large ne st τ ex cov split self integral
  exact ⟨P.toral (distinct_coefficients ne),Y,hy,
    Sim.Away.Quadratic.inertialLocalized.toral t _ (ZMod ℓ) (distinct_coefficients ne) v⟩

end
end ACSP.Picard
