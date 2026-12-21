import ACSP.LocalFrobenius
import ACSP.InertiaPlaces

/-! # Global Frobenius elements from embeddings of algebraic closures -/
namespace ACSP.FiniteIdeles
open LocalInertia OddDivision NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  LocalInertia.closureNorm LocalInertia.ultra
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)
local notation "G" => Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F)


def embeddingAt : AlgebraicClosure F →ₐ[F] Ω := IsAlgClosed.lift

def localAt : G := (arithmetic_lift v).choose

def frobeniusAt : Galois F :=
  let : Algebra (AlgebraicClosure F) Ω := (embeddingAt v).toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) Ω :=
    IsScalarTower.of_algebraMap_eq (R := F) (S := AlgebraicClosure F) (A := Ω)
      fun x => ((embeddingAt v).commutes x).symm
  ((localAt v).restrictScalars F).restrictNormal (AlgebraicClosure F)

theorem embedding_action (x : AlgebraicClosure F) :
    embeddingAt v (frobeniusAt v x) = localAt v (embeddingAt v x) := by
  let : Algebra (AlgebraicClosure F) Ω := (embeddingAt v).toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) Ω :=
    IsScalarTower.of_algebraMap_eq (R := F) (S := AlgebraicClosure F) (A := Ω)
      fun y => ((embeddingAt v).commutes y).symm
  exact ((localAt v).restrictScalars F).restrictNormal_commutes (AlgebraicClosure F) x

end
end ACSP.FiniteIdeles
