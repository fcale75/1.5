import ACSP.WeilVanishing
import ACSP.OddQuotient
import ACSP.ProperFrame

/-!
# Vanishing on the direct limit over the standard symmetric space

Once the archimedean bounds are established, proper discontinuity
does not have to be supplied with the spectral input.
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

def vanishing [Fact t.Prime] [Finite I] (k : Type) [Field k] (σ : I → E →+* ℚ_[t])
    (Y : Domain (GU H)) : Prop :=
  ∃ V : OpenSubgroup D.T, ∀ U : OpenSubgroup D.T, U ≤ D.base ⊓ V →
    let _ : MulAction (GU H) (D.T ⧸ U.toSubgroup) := Cosets.left D.diag U.toSubgroup
    Nonempty (SplitVanishing (Ball.Copies.cohomology
      ((atSplit σ (fun _ => 1)).comp (GU H).subtype) (D.T ⧸ U.toSubgroup) Y.D k))

open QuasiSplit
theorem to_quotients [Fact t.Prime] [Finite I] {σ : I → E →+* ℚ_[t]}
    (M : Ambient t (witt (1 : E))) {Y : Domain (GU (witt (1:E)))}
    (h : M.vanishing k σ Y) (cov : Covers σ) (bounds : BoundedAtInfinity E Y.D) :
    M.quotients k σ Y := by
  obtain ⟨V,v⟩ := h
  refine ⟨V,fun U hu => ⟨?_,⟨(v U hu).some.input⟩⟩⟩
  have cp : IsCompact (U : Set M.T) :=
    (M.small_compact V).of_isClosed_subset U.isClosed hu
  exact (M.small_integral V).proper cov bounds cp (M.base ⊓ V).isOpen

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

def OneVanishing (Y : Sim.Domain (Sim.GU (witt (1 : E)))) : Prop :=
  IsCMField E → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → SplitAt E t →
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
      (Sim.Away.full t (witt (1 : E))).vanishing (AlgebraicClosure (ZMod ℓ)) τ Y

theorem OneVanishing.quotient {Y : Sim.Domain (Sim.GU (witt (1 : E)))}
    (h : OneVanishing a Y) (bounds : Sim.BoundedAtInfinity E Y.D) : OneQuotient a Y := by
  intro cm ℓ hl
  obtain ⟨b,v⟩ := h cm ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex
  have st' : SplitAt F t := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  exact Sim.Away.Ambient.to_quotients _ (v t gt large ne st τ ex)
    (EmbeddingPrime.quadratic st' τ ex) bounds

end
end
end ACSP.Picard

