import ACSP.ColumnProjection
import ACSP.AlbertCoordinates
import ACSP.IndefiniteStrong

/-! # The adelic homomorphism from each selected quaternionic plane -/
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

theorem columns_dense {ξ : F →+* ℝ} (norm : P.toPair.model.NormTheorem) (neg : ξ d.val < 0) :
    DenseRange (P.columns d) := by
  have : CharZero P.algebra :=
    (RingHom.charZero_iff (algebraMap F P.algebra).injective).mp inferInstance
  have pos : 0 < ξ ((rowWeights d) 1).val := by
    change 0 < ξ 1
    simp
  have dense := FiniteIsometries.strong_indefinite (d := rowWeights d)
    (i := 0) (j := 1) norm neg pos
  exact change_dense _ (columnEquiv P.toPair.model d).symm dense.dense

variable [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    [IsScalarTower (z.adicCompletion F) X X] [SMulCommClass (z.adicCompletion F) X X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [T2Space X] [ContinuousSMul (z.adicCompletion F) X]
    {S : ScalarStar F V} {Y : ScalarStar (z.adicCompletion F) X}
    (m : Models f P) (dim : finrank F V = finrank (z.adicCompletion F) X) (nd : M.Nondegenerate)
    {A : Type} [Group A] [TopologicalSpace A]
local notation "U" => automorphisms (weights c) Y
local notation "J" => space (weights c) Y
local notation "Γ" => automorphisms (weights d) S


set_option maxHeartbeats 1800000 in
include dim nd in
theorem inclusion [TopologicalSpace U] [IsTopologicalGroup A] [T2Space A]
    (top : IsInducing (fun g : U => fun p : J => (g.val p).val))
    (v : Factor U A) (vp : Continuous v.proj)
    (ρ : Γ →* A) (loc : v.proj.comp ρ = f.automorphism S Y dc dim nd)
    (E : FiniteCoordinates (d := d) (S := S) ρ) (sp : E.Supported z v)
    {ξ : F →+* ℝ} (norm : P.toPair.model.NormTheorem) (neg : ξ d.val < 0) :
    ∃ η : (P.finiteGroups d).H →* A, Continuous η ∧
      (∀ x, ρ (m.rational.subgroup P.toPair.model d S x) = η (P.columns d x)) ∧
      ∀ y, η ((P.columnFactor f dc).incl y) =
        v.incl (m.localModel.subgroup (P.toPair.extend f).model c Y y) := by
  have dense := P.columns_dense norm neg
  obtain ⟨η,ct,diag,sup⟩ := E.extend_plane z v P.toPair.model m.rational dense sp
  refine ⟨η,ct,diag,?_⟩
  have eq := P.projection_eq f dc m dim nd top v vp ρ loc dense η ct diag
  intro y
  have s : η ((P.columnFactor f dc).incl y) =
      v.incl (v.proj (η ((P.columnFactor f dc).incl y))) := sup _
  rw [s,eq,(P.columnFactor f dc).left]

end
end ACSP.Cayley.Composition.Subplane
