import ACSP.GeneralProper
import ACSP.AllArchimedean

/-!
# The ordinary cohomology input over any totally real field

For a form of signature (2,1) at one real embedding and definite
at the others use the negative lines at that embedding. The same
integer bound on the auxiliary primes is required for all the
diagonal forms. The depths used to prove proper discontinuity
are allowed to depend on the individual form and prime.
-/
namespace ACSP.Picard.Sim.Away
open NumberField Matrix Shear Topology Arithmetic
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] [Field k] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] {t : ℕ}
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space

namespace Ambient

theorem comparison [Fact t.Prime] [Finite I] {σ : I → E →+* ℚ_[t]}
    {A : GL (Fin 3) E} (M : Ambient t A.val) {Y : Domain (GU A.val)}
    (h : M.vanishing k σ Y) (cov : Covers σ) (bounds : MatrixBounds A.val Y.D)
    (tk : (t:k) ≠ 0) : M.spectral k σ := by
  apply M.spectral_of_betti _ tk
  apply M.betti_of_quotients (Y := Y)
  obtain ⟨V,v⟩ := h
  refine ⟨V,fun U hu => ⟨?_,⟨(v U hu).some.input⟩⟩⟩
  have cp : IsCompact (U : Set M.T) :=
    (M.small_compact V).of_isClosed_subset U.isClosed hu
  exact (M.small_integral V).proper_of_bounds (H := A) cov bounds cp (M.base ⊓ V).isOpen

end Ambient
end
end ACSP.Picard.Sim.Away

namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

def SurfaceVanishing : Prop :=
  ∀ ha : ∀ ν : F →+* ℝ, ν a < 0, IsCMField E →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → SplitAt E t →
    ∀ (d : Fin 3 → Fˣ), σ (d 0).val < 0 →
    (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    ∀ (φ : E →+* ℂ), extendsReal φ σ →
    ∀ (R : GL (Fin 3) ℂ) (basis : Sim.pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d)),
      (Sim.Away.full t (diagonalForm a d)).vanishing
        (AlgebraicClosure (ZMod ℓ)) τ (domainAt φ (conjugate_quadratic ha φ) basis)

variable {a σ}

set_option maxHeartbeats 900000 in
theorem SurfaceVanishing.unitary (surf : SurfaceVanishing a σ)
    (ha : ∀ ν : F →+* ℝ, ν a < 0) : UnitaryVanishing a σ := by
  intro cm ℓ hl
  obtain ⟨b,v⟩ := surf ha cm ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st d neg pos other τ ex
  obtain ⟨φ,u⟩ := extension (a := a) σ
  obtain ⟨R,hr⟩ := complex_basis (fun i => σ (d i).val) neg pos
  have basis : Sim.pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d) :=
    hr.trans (form_at u d).symm
  have st' : SplitAt F t := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  exact Sim.Away.Ambient.comparison
    (A := GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)) _
    (v t gt large ne st d neg pos other τ ex φ u R basis) (EmbeddingPrime.quadratic st' τ ex)
    (all_bounds ha u basis other)
    (CharP.cast_ne_zero_of_ne_of_prime (AlgebraicClosure (ZMod ℓ)) (Fact.out : t.Prime) ne)

end
end ACSP.Picard

