import ACSP.AdeleInclusion
import ACSP.FullSimilitudes

/-!
# The remaining input for the unitary surfaces

This hypothesis is about the whole space of adelic cosets for
the similitude group. At each sufficiently small level away from
t it asks for the spectral comparison on the degree one tower.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Auxiliary Picard Depth
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

def SurfaceTheorem (B : QuaternionModel F D) (d : Fin 3 → Fˣ) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t →
    SplitAt F t → ∀ (z : B.PlaneFrame d)
      (τ : (F →ₐ[ℚ] ℚ_[t]) → QuadraticAlgebra F B.a 0 →+* ℚ_[t]),
      (∀ i (x : F), τ i (algebraMap F (QuadraticAlgebra F B.a 0) x) = i x) →
        (Sim.Away.full t (Sim.frameForm z).val).spectral (AlgebraicClosure (ZMod ℓ)) τ

namespace AmbientPlane.LocalActions
variable {M : LocalGroups (HeightOneSpectrum (𝓞 F))} {Y : AmbientPlane B d M} {Q : Y.LocalActions}

theorem surfaces (std : Q.standard) (input : SurfaceTheorem B d) : Q.Surfaces := by
  intro ℓ hl
  obtain ⟨b,h⟩ := input ℓ
  refine ⟨b,?_⟩
  intro t ht large odd ne s v hv z
  exact ⟨Q.away_inclusion s v hv std z,fun τ ext =>
    ⟨Sim.Away.full t (Sim.frameForm z).val,h t large odd ne s z τ ext⟩⟩

end AmbientPlane.LocalActions

end
end ACSP.Arithmetic

