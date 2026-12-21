import ACSP.PELVanishing
import ACSP.PELGoodLattice
import ACSP.ConjugateBall
import ACSP.DomainVanishing

/-! # It suffices to treat the positive embedding on the polarized domain -/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

open Sim.PEL

def PolarizedVanishing : Prop :=
  ∀ ha : ∀ ν : F →+* ℝ, ν a < 0, IsCMField E →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → SplitAt E t →
    ∀ (d : Fin 3 → Fˣ), σ (d 0).val < 0 →
    (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    Polarized (diagonalForm a d) →
    Sim.Geometric.ReducedSimple a d →
    Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
    1 < Module.finrank ℂ (Variations d (Module.finBasis ℚ F)) →
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    ∀ (φ : E →+* ℂ), extendsReal φ σ → 0 < (φ (QuadraticAlgebra.omega : E)).im →
    ∀ (R : GL (Fin 3) ℂ) (basis : Sim.pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d)),
      (Sim.Away.full t (diagonalForm a d)).vanishing
        (AlgebraicClosure (ZMod ℓ)) τ (polarizedDomain φ (conjugate_quadratic ha φ) basis)

variable {a σ}


set_option maxHeartbeats 1250000 in
theorem PolarizedVanishing.pel (van : PolarizedVanishing a σ) : PELVanishing a σ := by
  intro ha cm ℓ hl
  obtain ⟨b,h⟩ := van ha cm ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st d neg pos other pol red simple dim τ ex cov _ φ ext R basis
  have v (ψ : E →+* ℂ) (u : extendsReal ψ σ) (hp : 0 < (ψ (QuadraticAlgebra.omega : E)).im)
      (A : GL (Fin 3) ℂ) (eq : Sim.pullForm A (witt (1:ℂ)) = ψ.mapMatrix (diagonalForm a d)) :
      (Sim.Away.full t (diagonalForm a d)).vanishing (AlgebraicClosure (ZMod ℓ)) τ
        (domainAt ψ (conjugate_quadratic ha ψ) eq) :=
    Sim.Away.Ambient.change_domain (toBall ψ (conjugate_quadratic ha ψ) eq)
      (toBall_act ψ (conjugate_quadratic ha ψ) eq)
      (h t gt large ne st d neg pos other pol red simple dim τ ex cov
        (Sim.Geometric.split_functor d st τ ex) (Sim.Geometric.selfDual_at_split d st τ ex) ψ u hp A eq)
  let δ := (QuadraticAlgebra.omega : E)
  rcases lt_trichotomy 0 (φ δ).im with hp | zero | hn
  · exact v φ ext hp R basis
  · have r := congrArg Complex.re (conjugate_quadratic ha φ δ)
    unfold δ at r
    rw [root_star,map_neg,Complex.neg_re,Complex.conj_re] at r
    exact False.elim ((map_ne_zero φ).mpr root_nonzero (Complex.ext (by rw [Complex.zero_re]; linarith only [r]) zero.symm))
  let ψ := (starRingEnd ℂ).comp φ
  have u : extendsReal ψ σ := by
    intro x
    rw [show ψ _ = starRingEnd ℂ (φ (algebraMap F E x)) from rfl,ext,Complex.conj_ofReal]
  have hp : 0 < (ψ δ).im := by
    change 0 < (starRingEnd ℂ (φ δ)).im
    rw [Complex.conj_im]
    exact neg_pos.mpr hn
  let e := conjugateDomain basis (conjugate_quadratic ha φ) (conjugate_quadratic ha ψ)
  apply Sim.Away.Ambient.change_domain e.symm _ (v ψ u hp _ (bar_basis basis))
  intro g x
  apply e.injective
  rw [e.apply_symm_apply,show e (g • e.symm x) = g • e (e.symm x) from
    conjugateDomain_act basis (conjugate_quadratic ha φ) (conjugate_quadratic ha ψ) g _,
    e.apply_symm_apply]

theorem PolarizedVanishing.surface (van : PolarizedVanishing a σ) : SurfaceVanishing a σ :=
  van.pel.surface

end
end ACSP.Picard
