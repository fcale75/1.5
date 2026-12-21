import ACSP.MilnorRealCover
import ACSP.MilnorPlane

/-! # From algebraic K₂ extensions to the metaplectic kernel -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
variable {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {R E : Type} [Group R] [Group E]

open Sp

structure Model (ρ : R →* M.H) where
  group : Type
  [gr : Group group]
  projection : group →* R
  rational : RationalCover F projection
  finite : LocalFamily M
  compat : rational.compatible finite ρ
  real : ∀ σ : F →+* ℝ, Nonempty (RealCoverAt rational σ)
  v : HeightOneSpectrum (𝓞 F)
  plane : GroupSp (Fin 1) (v.adicCompletion F) →* M.G v
  torus : finite.torus v plane

attribute [local instance] Model.gr

theorem Model.double {ρ : R →* M.H} [Group.IsPerfect R]
    (A : Model ρ) (sc : ∀ v, SecondCountableTopology (M.G v)) : HasDoubleClass ρ :=
  A.rational.double A.finite sc ρ A.compat (A.rational.split_of_covers A.real)
    ((A.finite.push sc).detected_of_plane A.v A.plane
      (A.finite.plane_formula sc A.v A.plane A.torus))

end
end ACSP.Milnor
