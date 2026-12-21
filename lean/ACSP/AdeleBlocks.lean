import ACSP.FiniteIsometries
import ACSP.SurfacePoints

/-!
# A compact open level for matrices in two by two blocks

Use the regular representation of the quadratic algebra. The
integral conditions are on each scalar entry in each block,
and the same conditions hold for the inverse.
-/
namespace ACSP.Picard.Sim.Away
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology Matrix Arithmetic
open scoped NumberField.AdeleRing Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "A" => 𝔸ᶠ[F]

open FiniteIdeles LocalIsometry Shear
theorem hausdorff (F : Type) [Field F] [NumberField F] : T2Space 𝔸ᶠ[F] := by
  let R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F
  let O := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (R v))
  exact inferInstanceAs (T2Space (RestrictedProduct R O cofinite))

theorem disconnected (F : Type) [Field F] [NumberField F] : TotallyDisconnectedSpace 𝔸ᶠ[F] := by
  constructor
  let f : 𝔸ᶠ[F] → ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F := fun x v => x v
  have ct : Continuous f := RestrictedProduct.continuous_coe
  exact isTotallyDisconnected_of_image ct.continuousOn
    (show Function.Injective f from fun _ _ e => FiniteAdeleRing.ext _ (congrFun e))
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

theorem units_td (R : Type) [Monoid R] [TopologicalSpace R] [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace Rˣ := by
  constructor
  exact isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

theorem matrix_td (I R : Type) [TopologicalSpace R] [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (Matrix I I R) :=
  inferInstanceAs (TotallyDisconnectedSpace (I → I → R))

attribute [local instance] hausdorff disconnected units_td matrix_td

def integers (F : Type) [Field F] [NumberField F] : Subring 𝔸ᶠ[F] where
  toSubmonoid := FiniteIdeles.integral F
  zero_mem' := fun v => (v.adicCompletionIntegers F).zero_mem
  add_mem' := fun hx hy v => add_mem (hx v) (hy v)
  neg_mem' := fun hx v => neg_mem (hx v)

abbrev Block (F : Type) [Field F] [NumberField F] := Matrix (Fin 2) (Fin 2) 𝔸ᶠ[F]
abbrev Space (F : Type) [Field F] [NumberField F] := 𝔸ᶠ[ℚ]ˣ × GL (Fin 3) (Block F)

def arrays (F : Type) [Field F] [NumberField F] : Subring (Mat (Block F)) :=
  (integers F).matrix.matrix

variable (F)
theorem open_arrays : IsOpen (arrays F : Set (Mat (Block F))) :=
  vectors_open _ (vectors_open _ (vectors_open _ (vectors_open _ (open_integral F))))

theorem compact_arrays : IsCompact (arrays F : Set (Mat (Block F))) :=
  vectors_compact _ (vectors_compact _ (vectors_compact _ (vectors_compact _ (FiniteIdeles.compact_integral F))))

def level : OpenSubgroup (Space F) where
  toSubgroup := (FiniteIdeles.integral ℚ).units.prod (arrays F).toSubmonoid.units
  isOpen' := (open_units ℚ).prod
    (((open_arrays F).preimage Units.continuous_val).inter
      ((open_arrays F).preimage (Units.continuous_val.comp continuous_inv)))

theorem compact_level : IsCompact (level F : Set (Space F)) :=
  (integral_units ℚ).prod (Submonoid.units_isCompact (S := (arrays F).toSubmonoid)
    (compact_arrays F))

theorem disconnected_space : TotallyDisconnectedSpace (Space F) := inferInstance

end
end ACSP.Picard.Sim.Away
