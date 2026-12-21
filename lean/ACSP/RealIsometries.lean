import ACSP.FullMetaplectic
import ACSP.AdelicCountable

/-! # The quaternionic group over all real embeddings -/
namespace ACSP.Arithmetic
noncomputable section
open Hermitian Hermitian.QuaternionModel Topology NumberField Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ)
namespace RealIsometries

theorem simply_connected_pi {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, SimplyConnectedSpace (X i)] : SimplyConnectedSpace (∀ i, X i) := by
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨inferInstance,?_⟩
  intro x y p q
  let a (i : ι) := p.map (continuous_apply i)
  let b (i : ι) := q.map (continuous_apply i)
  let h (i : ι) := (SimplyConnectedSpace.paths_homotopic (a i) (b i)).some
  exact ⟨{
    toFun := fun z i => h i z
    continuous_toFun := continuous_pi fun i => (h i).continuous
    map_zero_left := fun t => funext fun i => (h i).map_zero_left t
    map_one_left := fun t => funext fun i => (h i).map_one_left t
    prop' := fun t z hz => funext fun i => (h i).eq_fst t hz }⟩

abbrev points (τ : F →+* ℝ) :=
  LocalIsometry (B.localModel τ) (localDiagonal d τ)

abbrev full := ∀ τ : F →+* ℝ, points B d τ

def diagonal : (B.hermitian d).group →* full B d :=
  MonoidHom.pi fun τ => (LocalIsometry.model (B.localModel τ) (localDiagonal d τ)).symm.toMonoidHom.comp
    (B.localGroup d τ)

private def coefficients {P : Type} [NontriviallyNormedField P] [CompleteSpace P] (a b : P) :
    QuaternionAlgebra P a 0 b ≃ₜ (Fin 4 → P) :=
  (QuaternionAlgebra.linearEquivTuple a 0 b).toContinuousLinearEquiv.toHomeomorph

def chart (τ : F →+* ℝ) : B.Local τ ≃ₜ (Fin 4 → ℝ) :=
  coefficients _ _

theorem second_at (τ : F →+* ℝ) : SecondCountableTopology (points B d τ) := by
  have : SecondCountableTopology (B.Local τ) := (chart B τ).secondCountableTopology
  exact (LocalIsometry.embedding (B.localModel τ) (localDiagonal d τ)).secondCountableTopology

theorem compact_at (τ : F →+* ℝ) : LocallyCompactSpace (points B d τ) := by
  have : LocallyCompactSpace (B.Local τ) := (chart B τ).isClosedEmbedding.locallyCompactSpace
  exact (LocalIsometry.closed (B.localModel τ) (localDiagonal d τ)).locallyCompactSpace

variable [NumberField F] [IsTotallyReal F]

theorem metaplectic
    (sc : ∀ τ, SimplyConnectedSpace (points B d τ))
    (lc : ∀ τ, LocallyPathConnectedSpace (points B d τ))
    (pr : Nonempty (MeasurableMeta ((FiniteIsometries.diagonal B d).prod
      (diagonal B d)) ≃+ RootDual F))
    (U : OpenSubgroup (FiniteIsometries.groups B d).H)
    (cp : IsCompact (U : Set (FiniteIsometries.groups B d).H)) :
    Nat.card (MeasurableMeta (FiniteIsometries.diagonal B d)) = 2 := by
  have := FiniteIsometries.second B d U cp
  have := second_at B d
  have := compact_at B d
  have : SimplyConnectedSpace (full B d) := simply_connected_pi
  exact finite_metaplectic _ _ pr

end RealIsometries
end
end ACSP.Arithmetic
