import ACSP.EtalePrimeCohomology
import ACSP.ClassicalComplexPoints
import ACSP.ArtinDoubleQuotient
import Mathlib.Algebra.Module.Shrink

/-! # The two cohomology theories on a tower of schemes over the complex numbers -/
namespace ACSP.Picard.ComplexGeometry
open AlgebraicGeometry CategoryTheory
open Singular Sim.Ball.DoubleCosets
open scoped ACSP.Picard.Etale
noncomputable section
local notation "S" => Spec (CommRingCat.of ℂ)
variable {H : Type} [Group H] [TopologicalSpace H]
    {ℓ : ℕ} [Fact ℓ.Prime]
set_option maxHeartbeats 1800000

/-- Finite-coefficient comparison and finiteness for all separated
finite-type schemes over the complex numbers. -/
structure PrimeArtin (ℓ : ℕ) [Fact ℓ.Prime] where
  finite : ∀ (X : Over (S)) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom], Finite (Etale.group ℓ 1 X.left)
  compare : ∀ (X : Over (S)) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom], Etale.group ℓ 1 X.left ≃ₗ[ZMod ℓ] H1 (Point X) (ZMod ℓ)
  natural : ∀ {X Y : Over (S)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (f : X ⟶ Y) (x : Etale.group ℓ 1 Y.left),
    compare X (Etale.pull ℓ 1 f.left x) =
      Singular.pullback (analyticMap f) (ZMod ℓ) (compare Y x)

structure SchemeTower (H : Type) [Group H] [TopologicalSpace H] where
  space : CompactLevel H → Over (S)
  [ft : ∀ K, LocallyOfFiniteType (space K).hom]
  [qc : ∀ K, QuasiCompact (space K).hom]
  [sep : ∀ K, IsSeparated (space K).hom]
  shift : ∀ {J K : CompactLevel H} {a : H}, J.permits K a → (space J ⟶ space K)
  fixed : ∀ {K : CompactLevel H} {a : H} (h : K.permits K a), a ∈ K.group → shift h = 𝟙 _
  comp : ∀ {L J K : CompactLevel H} {a b c : H} (h : J.permits K a) (j : L.permits J b)
    (p : L.permits K c), b*a = c → shift j ≫ shift h = shift p

attribute [local instance] SchemeTower.ft SchemeTower.qc SchemeTower.sep

namespace SchemeTower
variable (T : SchemeTower H) (u : PrimeArtin ℓ)

def betti : BettiTower H where
  points K := Point (T.space K)
  shift _ _ _ h := analyticMap (T.shift h)

theorem law : T.betti.functorial := by
  constructor
  · intro K a h mem
    exact (congrArg analyticMap (T.fixed h mem)).trans (ident _)
  intro J K L a b c h j p eq
  exact (composition (T.shift j) (T.shift h)).trans (congrArg analyticMap (T.comp h j p eq))

theorem small (u : PrimeArtin ℓ) (K : CompactLevel H) : Small.{0} (Etale.group ℓ 1 (T.space K).left) := by
  have := u.finite (T.space K)
  infer_instance

end SchemeTower
end
end ACSP.Picard.ComplexGeometry
