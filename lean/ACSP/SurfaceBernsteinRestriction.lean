import ACSP.SpectralBernsteinRestriction
import ACSP.FixedBernsteinSurface

/-! # From the paper's local and geometric inputs to ordinary Bernstein vanishing -/
namespace ACSP.Picard
open NumberField Auxiliary Hermitian.QuaternionModel Sim.PEL
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)] {σ : F →+* ℝ} {c : Fˣ}

local instance : NumberField (QuadraticAlgebra F a 0) := NumberField.of_module_finite F _

set_option maxHeartbeats 1500000 in
theorem FiniteHeckeSurface.bernstein (h : FiniteHeckeSurface a σ c) :
    FixedBernsteinSurface a σ c := by
  intro ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split self integral
  obtain ⟨P,W,hW⟩ := hb t gt large ne st τ ex cov split self integral
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F (QuadraticAlgebra F a 0))
  have : Nonempty (F →ₐ[ℚ] ℚ_[t]) := Fintype.card_pos_iff.mp
    (by rw [hf.count]; exact Module.finrank_pos)
  refine ⟨W,fun U le cp d => ?_⟩
  exact P.finite_vanishing (distinct_coefficients ne) d (hW U le cp d)

end
end ACSP.Picard
