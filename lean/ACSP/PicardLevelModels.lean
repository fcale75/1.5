import ACSP.ComplexSchemeTower
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Individual complex models of the adelic quotients

A morphism between these models is determined by the map of the
uniformizing domains. The levels may have torsion, and we assume
neither properness nor smoothness. -/
namespace ACSP.Picard.ComplexGeometry
open AlgebraicGeometry CategoryTheory Sim.Ball.DoubleCosets Topology
noncomputable section
local notation "S" => Spec (CommRingCat.of ℂ)
variable {Γ H D : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [TopologicalSpace D] [MulAction Γ D] {ι : Γ →* H}
set_option maxHeartbeats 1800000

theorem mapPoint_ext {X Y : Over (Spec (CommRingCat.of ℂ))}
    [IsReduced X.left] [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] {f g : X ⟶ Y}
    (h : ∀ x : Point X, mapPoint f x = mapPoint g x) : f = g := by
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  ext1
  refine ext_of_apply_eq Y.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
    ((Over.w f).trans (Over.w g).symm)
  intro y _ hy
  let x : Point X := ⟨Over.homMk (pointOfClosedPoint X.hom y hy)
    (pointOfClosedPoint_comp X.hom y hy)⟩
  let t : S := IsLocalRing.closedPoint ℂ
  have ex : x.hom.left t = y := pointOfClosedPoint_apply X.hom y hy t
  rw [← ex]
  exact congrArg (fun z : Point Y => z.hom.left t) (h x)

structure LevelModels (ι : Γ →* H) (D : Type) [TopologicalSpace D] [MulAction Γ D] where
  space : CompactLevel H → Over (S)
  [ft : ∀ K, LocallyOfFiniteType (space K).hom]
  [qc : ∀ K, QuasiCompact (space K).hom]
  [sep : ∀ K, IsSeparated (space K).hom]
  [red : ∀ K, IsReduced (space K).left]
  chart : ∀ K, C(H × D,Point (space K))
  quotient : ∀ K, IsQuotientMap (chart K)
  fibers : ∀ K z w, chart K z = chart K w ↔
    ∃ (γ : Γ) (u : H), u ∈ K.group ∧ z.1 = ι γ * w.1 * u ∧ z.2 = γ • w.2

attribute [local instance] LevelModels.ft LevelModels.qc LevelModels.sep LevelModels.red
namespace LevelModels
variable (X : LevelModels ι D) {J K : CompactLevel H}

theorem ext_chart {f g : X.space J ⟶ X.space K}
    (h : ∀ x d, mapPoint f (X.chart J (x,d)) = mapPoint g (X.chart J (x,d))) : f = g := by
  apply mapPoint_ext
  intro p
  obtain ⟨⟨x,d⟩,rfl⟩ := (X.quotient J).surjective p
  exact h x d

def realizes (a : H) (f : X.space J ⟶ X.space K) : Prop :=
  ∀ x d, mapPoint f (X.chart J (x,d)) = X.chart K (x*a,d)

theorem realizes.unique {a : H} {f g : X.space J ⟶ X.space K}
    (hf : X.realizes a f) (hg : X.realizes a g) : f = g :=
  X.ext_chart fun x d => (hf x d).trans (hg x d).symm

theorem realizes.comp {L : CompactLevel H} {a b : H}
    {f : X.space J ⟶ X.space K} {g : X.space L ⟶ X.space J}
    (hg : X.realizes b g) (hf : X.realizes a f) : X.realizes (b*a) (g ≫ f) := by
  intro x d
  rw [← mul_assoc,← hf,← hg]
  exact congrArg Point.mk (Category.assoc _ _ _).symm

theorem realizes_identity (a : H) (ha : a ∈ K.group) : X.realizes a (𝟙 (X.space K)) := by
  intro x d
  change analyticMap _ (X.chart K (x,d)) = _
  rw [ident,ContinuousMap.id_apply]
  exact ((X.fibers K (x*a,d) (x,d)).mpr ⟨1,a,ha,by simp,by simp⟩).symm

end LevelModels

end
end ACSP.Picard.ComplexGeometry
