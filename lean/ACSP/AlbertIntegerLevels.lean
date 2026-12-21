import ACSP.AdelicMatrixCompletion
import ACSP.AlbertFiniteAdeles

/-! # Integral points of the automorphism group of the Albert algebra -/
namespace ACSP.Cayley.Double
open Module Topology Hermitian Filter NumberField IsDedekindDomain Arithmetic
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "J" => space (weights d) S
local notation "Γ" => automorphisms (weights d) S
open scoped LocalAlbert

namespace Fiber
open Arithmetic.AmbientPlane.LocalActions
variable {I : Type} [Fintype I] [DecidableEq I]
    (T : ∀ v : HeightOneSpectrum (𝓞 F), Fiber M v)
    (nd : M.Nondegenerate) (b : Basis I F (space (weights d) S))
local notation "Idx" => Bool × I × I


open Levels Arithmetic.Principal
open scoped Classical
local notation "L" => groups T nd b
local notation "δ" => diagonal T nd b


def rationalMatrix : Γ →* Matrix I I F where
  toFun g := LinearMap.toMatrix b b g.val.toLinearMap
  map_one' := LinearMap.toMatrix_id b
  map_mul' g h := LinearMap.toMatrix_comp b b b g.val.toLinearMap h.val.toLinearMap

omit [NumberField F] [Nontrivial V] [FiniteDimensional F V] in
theorem rational_entry (g : Γ) (i k : I) :
    rationalMatrix b g i k = b.coord i (g.val (b k)) := LinearMap.toMatrix_apply b b _ _ _

omit [NumberField F] [Nontrivial V] [FiniteDimensional F V] in
theorem rational_injective : Function.Injective (rationalMatrix b) := by
  intro g h e
  have eq : g.val.toLinearMap = h.val.toLinearMap := (LinearMap.toMatrix b b).injective e
  exact Subtype.ext (LinearEquiv.ext fun x => LinearMap.congr_fun eq x)

def integralBox : LocalGroups.Box (groups T nd b) :=
  ⟨(L).K,fun v => isCompact_iff_compactSpace.mpr ((T v).level_compact nd b),
    Eventually.of_forall fun _ => rfl⟩

local notation "U" => LocalGroups.Box.level (integralBox T nd b)
local notation "Δ" => lattice (diagonal T nd b) (LocalGroups.Box.level (integralBox T nd b))
local notation "m₀" => MonoidHom.comp (rationalMatrix b) (Subgroup.subtype
  (lattice (diagonal T nd b) (LocalGroups.Box.level (integralBox T nd b))))

theorem integral_iff (g : Γ) :
    g ∈ Δ ↔ (∀ i k, rationalMatrix b g i k ∈ (algebraMap (𝓞 F) F).range) ∧
      (∀ i k, rationalMatrix b g⁻¹ i k ∈ (algebraMap (𝓞 F) F).range) := by
  have one (a : Γ) (ha : a ∈ Δ) (i k : I) :
      rationalMatrix b a i k ∈ (algebraMap (𝓞 F) F).range := by
    rw [integer_iff,rational_entry]
    intro w
    rw [← (T w).loc_entry nd b a]
    exact ha w (false,i,k)
  refine ⟨fun h => ⟨one g h,one g⁻¹ ((Δ).inv_mem h)⟩,?_⟩
  rintro ⟨a,c⟩ w ⟨t,i,k⟩
  cases t
  · change LocalAlbert.mat ((T w).basis nd b) ((T w).loc nd d S g) i k ∈ w.adicCompletionIntegers F
    rw [(T w).loc_entry,← rational_entry]
    exact (integer_iff _).mp (a i k) w
  change LocalAlbert.mat ((T w).basis nd b) ((T w).loc nd d S g)⁻¹ i k ∈ w.adicCompletionIntegers F
  rw [← map_inv,(T w).loc_entry,← rational_entry]
  exact (integer_iff _).mp (c i k) w

def matrixLevels : MatrixLevels (atLevel δ (U).toSubgroup) m₀ where
  localMat w := (LocalAlbert.mat ((T w).basis nd b)).comp
    ((LocalGroups.factor (L) w).proj.comp (U).toSubgroup.subtype)
  entries w i k := by
    have c : Continuous (fun g : (U).toSubgroup => (g.val w : (L).G w)) :=
      ((continuous_apply w).comp RestrictedProduct.continuous_coe).comp continuous_subtype_val
    exact (continuous_apply_apply i k).comp
      ((LocalAlbert.embedding ((T w).basis nd b)).continuous.comp c)
  integral w g i k := g.property w (false,i,k)
  separates := by
    intro g h
    apply Subtype.ext
    apply RestrictedProduct.ext
    intro w
    apply (LocalAlbert.injective ((T w).basis nd b))
    change LocalAlbert.mat _ (g.val w) = LocalAlbert.mat _ 1
    rw [map_one]
    exact h w
  agrees := by
    intro w g i k
    rw [MonoidHom.comp_apply,rational_entry]
    exact (T w).loc_entry nd b g.val i k

end Fiber
end
end ACSP.Cayley.Double
