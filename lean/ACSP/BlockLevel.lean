import ACSP.BlockDiagonal
import ACSP.LocalBlockIntegral
import ACSP.AdelicClosure

/-!
# The closure of the rational similitudes outside t

All matrices are over the base field's finite adeles. Use the
closure of the rational group, so the cosets at any open level
form the orbit of the identity under the rational group.
-/
namespace ACSP.Picard.Sim.Away
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology Matrix Arithmetic
open scoped NumberField.AdeleRing Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "A" => 𝔸ᶠ[F]

open Shear
variable {a : F}
local notation "E" => QuadraticAlgebra F a 0

attribute [local instance] hausdorff disconnected_space
variable [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local instance : NumberField E := NumberField.of_module_finite F E
variable (t : ℕ) (H : Mat (QuadraticAlgebra F a 0))

abbrev group := adelic (points t a) (GU H)

def δ : GU H →* group t H := Arithmetic.diagonal (points t a) (GU H)

def K : OpenSubgroup (group t H) := sublevel (points t a) (GU H) (level F)

theorem compact : IsCompact (K t H : Set (group t H)) :=
  sublevel_compact _ _ _ (compact_level F)

theorem dense : DenseRange (δ t H) := diagonal_dense _ _

theorem closed : IsClosedEmbedding (group t H).subtype :=
  IsClosedEmbedding.subtypeVal (p := fun y => y ∈ group t H)
    (Subgroup.isClosed_topologicalClosure _)

theorem integral : IntegralAway t (δ t H) (K t H).toSubgroup := by
  constructor
  · intro x hx v hv
    have h : (scalar ℚ t x.val.1).val v ∈ v.adicCompletionIntegers ℚ := hx.1.1 v
    rw [scalar_other v hv,mem_adicCompletionIntegers] at h
    exact (v.valuedAdicCompletion_eq_valuation' x.val.1.val) ▸ h
  intro x hx v hv i j
  let w := v.under (𝓞 F)
  have hw : (t : 𝓞 F) ∉ w.asIdeal := under_away v hv
  have bound (k l : Fin 2) : w.valuation F (regular a (x.val.2.val i j) k l) ≤ 1 := by
    have h : (blocks t a x.val.2).val i j k l w ∈ w.adicCompletionIntegers F :=
      hx.2.1 i j k l w
    rw [entry_other w hw,mem_adicCompletionIntegers] at h
    exact (w.valuedAdicCompletion_eq_valuation' (regular a (x.val.2.val i j) k l)) ▸ h
  exact entry_integral v _ (bound 0 0) (bound 1 0) (bound 0 1)

end
end ACSP.Picard.Sim.Away
