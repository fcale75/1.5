import ACSP.ContinuousColumns
import ACSP.AlbertSubgroupMap
import ACSP.LocalAlbert

/-! # The local action of the adelic plane -/
namespace ACSP.Cayley.Composition.Subplane
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Double Arithmetic Detection
open Topology Matrix Module
open scoped Matrix
attribute [local instance] ring PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
noncomputable section
variable {F V K : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    {M : Composition F V} [NontriviallyNormedField K] {σ : F →+* K}
    (P : Subplane M σ) {z : HeightOneSpectrum (𝓞 F)} {X : Type}
    [NonAssocRing X] [Module (z.adicCompletion F) X] [StarRing X] [Nontrivial X]
    {N : Composition (z.adicCompletion F) X}
    (f : Extension M N (algebraMap F (z.adicCompletion F))) {d : Fˣ} {c : (z.adicCompletion F)ˣ}
    (dc : algebraMap F (z.adicCompletion F) d.val = c.val)

open scoped Quaternion in
private theorem regular_scalar {L : Type} [NontriviallyNormedField L] [CompleteSpace L] (a b : L) :
    ContinuousSMul L ℍ[L,a,b] := inferInstance

theorem projection_continuous : Continuous (P.columnFactor f dc).proj := by
  have : ContinuousSMul (z.adicCompletion F) (P.extended f) :=
    regular_scalar (P.toPair.extend f).a (P.toPair.extend f).b
  let T := FiniteIsometries.factors P.toPair.model (rowWeights d)
  apply (P.identify f).column_continuous (P.toPair.extend f).model dc
    (fun u => T.model z (((P.finiteGroups d).factor z).proj u))
  intro x
  exact (continuous_apply x).comp ((T.topology z).continuous.comp ((P.finiteGroups d).projection z))

variable [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    [IsScalarTower (z.adicCompletion F) X X] [SMulCommClass (z.adicCompletion F) X X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [T2Space X] [ContinuousSMul (z.adicCompletion F) X]
    {S : ScalarStar F V} {Y : ScalarStar (z.adicCompletion F) X}
    (m : Models f P) (dim : finrank F V = finrank (z.adicCompletion F) X) (nd : M.Nondegenerate)
    {A : Type} [Group A] [TopologicalSpace A]
local notation "U" => automorphisms (weights c) Y
local notation "J" => space (weights c) Y
local notation "Γ" => automorphisms (weights d) S

set_option maxHeartbeats 1200000 in
include dim nd in
theorem projection_eq [TopologicalSpace U]
    (top : IsInducing (fun g : U => fun p : J => (g.val p).val))
    (v : Factor U A) (vp : Continuous v.proj)
    (ρ : Γ →* A) (loc : v.proj.comp ρ = f.automorphism S Y dc dim nd)
    (dense : DenseRange (P.columns d))
    (η : (P.finiteGroups d).H →* A) (ct : Continuous η)
    (diag : ∀ x, ρ (m.rational.subgroup P.toPair.model d S x) = η (P.columns d x)) :
    ∀ x, v.proj (η x) =
      m.localModel.subgroup (P.toPair.extend f).model c Y ((P.columnFactor f dc).proj x) := by
  have inj : Function.Injective (fun g : U => fun p : J => (g.val p).val) := by
    intro g h e
    apply Subtype.ext
    apply LinearEquiv.ext
    intro p
    exact Subtype.ext (congrFun e p)
  have : T2Space U := (show IsEmbedding _ from ⟨top,inj⟩).t2Space
  have : ContinuousSMul (z.adicCompletion F) (P.extended f) :=
    regular_scalar (P.toPair.extend f).a (P.toPair.extend f).b
  have sub := m.localModel.continuous_subgroup (P.toPair.extend f).model c Y top
  intro x
  refine congrFun (dense.equalizer (vp.comp ct) (sub.comp (P.projection_continuous f dc)) ?_) x
  funext g
  simp only [Function.comp_apply,← diag]
  rw [← MonoidHom.comp_apply,loc]
  exact m.subgroup_map dc ((P.columnFactor f dc).proj.comp (P.columns d))
    (P.columnFactor_entries f dc) S Y dim nd g

end
end ACSP.Cayley.Composition.Subplane
