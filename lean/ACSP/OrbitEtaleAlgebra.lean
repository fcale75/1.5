import ACSP.OrbitTensorProduct
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # The inclusion of the invariant ring is finite étale and faithfully flat

The graph decomposition gives the split cover after base change to B.
Projectivity and lying over make this base change faithfully flat.
-/
namespace ACSP.FreeAction
open scoped TensorProduct
noncomputable section
variable {B G : Type} [CommRing B] [Group G] (ρ : G →* (B ≃+* B))
set_option maxHeartbeats 1300000
local notation "A" => (fixed ρ : Type)

variable [Finite G]

theorem finite_etale (h : free ρ) :
    Module.Finite A B ∧ Module.FaithfullyFlat A B ∧ Algebra.Etale A B := by
  let _ := Fintype.ofFinite G
  obtain ⟨finite,proj⟩ := finite_projective ρ h
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (fun _ _ e => Subtype.ext e)
  have faithful : Module.FaithfullyFlat A B :=
    Module.FaithfullyFlat.of_comap_surjective (Algebra.IsIntegral.comap_surjective A B)
  have : Algebra.Etale B (B ⊗[A] B) := Algebra.Etale.of_equiv (graphEquiv ρ h).symm
  exact ⟨finite,faithful,Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat B⟩

end
end ACSP.FreeAction
