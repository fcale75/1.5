import ACSP.BettiInput
import ACSP.OneSurface

/-!
# Vanishing for the ordinary cohomology of a single unitary group

For every sufficiently small level away from the auxiliary prime
use the tower of quotients for the standard Hermitian form.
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
variable {H : Mat (QuadraticAlgebra F a 0)} (D : Ambient t H)

def betti [Fact t.Prime] (k : Type) [Field k] (σ : I → E →+* ℚ_[t]) : Prop :=
  ∃ V : OpenSubgroup D.T, ∀ U : OpenSubgroup D.T, U ≤ D.base ⊓ V →
    Nonempty (Cosets.BettiInput D.diag (atSplit σ (fun _ => 1)) U.toSubgroup k)

theorem spectral_of_betti [Fact t.Prime] [Finite I] {σ : I → E →+* ℚ_[t]}
    (h : D.betti k σ) (tk : (t:k) ≠ 0) : D.spectral k σ := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L,fun U hu => ?_⟩
  obtain ⟨c⟩ := hL U hu
  exact c.spectral tk

end Ambient
end
end ACSP.Picard.Sim.Away

namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian Hermitian.QuaternionModel Arithmetic QuasiSplit
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F]

section
variable (a : F) [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

def OneBetti : Prop :=
  IsCMField E → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → SplitAt E t →
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
      (Sim.Away.full t (witt (1 : E))).betti (AlgebraicClosure (ZMod ℓ)) τ

theorem OneBetti.surface (h : OneBetti a) : OneSurface a := by
  intro cm ℓ hl
  obtain ⟨b,v⟩ := h cm ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex
  exact Sim.Away.Ambient.spectral_of_betti _ (v t gt large ne st τ ex)
    (CharP.cast_ne_zero_of_ne_of_prime (AlgebraicClosure (ZMod ℓ)) (Fact.out : t.Prime) ne)

end
end
end ACSP.Picard
