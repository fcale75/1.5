import ACSP.PrimeTopology
import ACSP.FrobeniusPlaces
import ACSP.RootAtPlace

/-!
# The decomposition map for the chosen embedding

The local absolute Galois group acts on the embedded algebraic
closure of the number field. To check continuity it suffices to fix
the images of a basis of any finite extension.
-/
namespace ACSP.FiniteIdeles
open Topology Filter NumberField IsDedekindDomain TwoLines
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

attribute [local instance] Hermitian.PrimeTopology.charZero
namespace FrobeniusPlaces
variable (C : FrobeniusPlaces F) (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)

def decomposition : Galois K →* Galois F :=
  let : Algebra (AlgebraicClosure F) Ω := (C.embed v).toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) Ω :=
    IsScalarTower.of_algebraMap_eq (R := F) (S := AlgebraicClosure F) (A := Ω) fun x => (C.base v x).symm
  (AlgEquiv.restrictNormalHom (AlgebraicClosure F)).comp (AlgEquiv.restrictScalarsHom F)

theorem decomposition_action (g : Galois K) (x : AlgebraicClosure F) :
    C.embed v (C.decomposition v g x) = g (C.embed v x) := by
  let : Algebra (AlgebraicClosure F) Ω := (C.embed v).toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) Ω :=
    IsScalarTower.of_algebraMap_eq (R := F) (S := AlgebraicClosure F) (A := Ω) fun a => (C.base v a).symm
  exact (g.restrictScalars F).restrictNormal_commutes (AlgebraicClosure F) x

theorem frob_in_range : C.frob v ∈ (C.decomposition v).range := by
  refine ⟨C.lift v,AlgEquiv.ext fun x => (C.embed v).injective ?_⟩
  rw [C.decomposition_action,C.action]

def completion : LocalEmbedding (C.decomposition v) K where
  L := Ω
  base := algebraMap F K
  ι := C.embed v
  comm := C.base v
  τ := MonoidHom.id _
  equiv := C.decomposition_action v
  rational x := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr

theorem decomposition_continuous : Continuous (C.decomposition v) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hu
  rw [map_one,krullTopology_mem_nhds_one_iff] at hu
  obtain ⟨E,hE,sub⟩ := hu
  let b := Module.finBasis F E
  have fix : ∀ᶠ g : Galois K in 𝓝 1, ∀ i, C.decomposition v g (b i) = (b i).val := by
    apply eventually_all.mpr
    intro i
    have h := (stabilizer_isOpen_of_isIntegral («K» := K) (C.embed v (b i))).mem_nhds
      (show (1 : Galois K) ∈ MulAction.stabilizer (Galois K) (C.embed v (b i)) from
        Subgroup.one_mem _)
    filter_upwards [h] with g hg
    apply (C.embed v).injective
    rw [C.decomposition_action]
    exact hg
  filter_upwards [fix] with g hg
  apply sub
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  have e : (C.decomposition v g).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap :=
    b.ext hg
  exact DFunLike.congr_fun e (⟨x,hx⟩ : E)

end FrobeniusPlaces
end
end ACSP.FiniteIdeles

