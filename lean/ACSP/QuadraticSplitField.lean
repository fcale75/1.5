import ACSP.ArtinFromProduct
import ACSP.CompletionGalois

/-! # Embedding the fixed field of the quadratic character at a split place -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
noncomputable section
variable {F : Type} [Field F] [NumberField F] {ε : Quadratic (Galois F)}
    {C : FrobeniusPlaces F} {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "E" => IntermediateField.fixedField ε.ker
local notation "K" => v.adicCompletion F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)


namespace Quadratic

theorem field (lc : IsLocallyConstant ε) : NumberField E := by
  have : FiniteDimensional F E := by
    apply (InfiniteGalois.isOpen_iff_finite _).mp
    let H : ClosedSubgroup (Galois F) := ⟨ε.ker,lc.isClosed_fiber 1⟩
    have eq : (E).fixingSubgroup = ε.ker := InfiniteGalois.fixingSubgroup_fixedField H
    rw [eq]
    exact lc.isOpen_fiber 1
  exact NumberField.of_module_finite F E

attribute [local instance] Hermitian.PrimeTopology.charZero

theorem split (s : ∀ g, ε (C.decomposition v g) = 1) :
    ∃ f : (E) →+* (K), (∀ x, algebraMap (K) (Ω) (f x) = C.embed v x.val) ∧
      ∀ x : F, f (algebraMap F (E) x) = algebraMap F (K) x := by
  let i := algebraMap (K) (Ω)
  have fixed (x : E) : C.embed v x.val ∈ Set.range i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    rw [← C.decomposition_action]
    exact congrArg _ ((IntermediateField.mem_fixedField_iff _ _).mp x.property _ (s g))
  choose f hf using fixed
  have add (x y : E) : f (x+y) = f x + f y := i.injective (by
    rw [map_add,hf,hf,hf]
    exact map_add (C.embed v) _ _)
  have mul (x y : E) : f (x*y) = f x * f y := i.injective (by
    rw [map_mul,hf,hf,hf]
    exact map_mul (C.embed v) _ _)
  have one : f 1 = 1 := i.injective (by rw [hf,map_one]; exact map_one (C.embed v))
  have zero : f 0 = 0 := i.injective (by rw [hf,map_zero]; exact map_zero (C.embed v))
  let m : (E) →+* (K) :=
    { toFun := f
      map_add' := add
      map_mul' := mul
      map_one' := one
      map_zero' := zero }
  refine ⟨m,hf,fun x => i.injective ?_⟩
  exact (hf _).trans (C.base v x)

end Quadratic
end
end ACSP.TwoLines
