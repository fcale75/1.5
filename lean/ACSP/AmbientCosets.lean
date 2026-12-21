import ACSP.BlockLevel
import ACSP.SimilitudeCosets

/-!
# Using all the cosets of an adelic level

The closure of the rational similitudes can be smaller than the
adelic group. Use a closed group containing the rational points
and intersect the integral level with any prescribed small level.
The eigenvector construction can then be made directly on the
whole space of cosets.
-/
namespace ACSP.Picard.Sim.Away
open NumberField Matrix Shear Topology Arithmetic
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] [Field k] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] {t : ℕ}
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space

structure Ambient (t : ℕ) (H : Mat (QuadraticAlgebra F a 0)) where
  T : Subgroup (Space F)
  cl : IsClosed (T : Set (Space F))
  mem : ∀ x : GU H, points t a x.val ∈ T

namespace Ambient
variable {H : Mat (QuadraticAlgebra F a 0)} (D : Ambient t H)

theorem contains : group t H ≤ D.T := by
  apply closure_minimal _ D.cl
  rintro _ ⟨x,hx,rfl⟩
  exact D.mem ⟨x,hx⟩

def diag : GU H →* D.T := (Subgroup.inclusion D.contains).comp (δ t H)

theorem inclusion : IsClosedEmbedding (Subgroup.inclusion D.contains) := by
  apply IsClosedEmbedding.of_comp (g := D.T.subtype) IsEmbedding.subtypeVal
  exact closed t H

def base : OpenSubgroup D.T where
  toSubgroup := (level F).toSubgroup.comap D.T.subtype
  isOpen' := (level F).isOpen.preimage continuous_subtype_val

theorem compact_base : IsCompact (D.base : Set D.T) :=
  (IsClosedEmbedding.subtypeVal (p := fun x => x ∈ D.T) D.cl).isCompact_preimage (compact_level F)

theorem small_compact (V : OpenSubgroup D.T) : IsCompact (↑(D.base ⊓ V) : Set D.T) :=
  D.compact_base.inter_right V.isClosed

theorem small_integral (V : OpenSubgroup D.T) :
    IntegralAway t D.diag (D.base ⊓ V).toSubgroup := by
  exact ⟨fun x hx => (integral t H).multiplier x hx.1,
    fun x hx => (integral t H).entries x hx.1⟩

def spectral [Fact t.Prime] (k : Type) [Field k] (σ : I → E →+* ℚ_[t]) : Prop :=
  ∃ V : OpenSubgroup D.T, ∀ U : OpenSubgroup D.T, U ≤ D.base ⊓ V →
    Nonempty (Cosets.SpectralInput D.diag (atSplit σ (fun _ => 1)) U.toSubgroup k)

end Ambient

end
end ACSP.Picard.Sim.Away
