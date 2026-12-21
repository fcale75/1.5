import ACSP.AlbertTensorIdentities

/-! # The octonion algebra at every finite place -/
namespace ACSP.Cayley.Composition.Tensor
open Module TensorProduct Double
open scoped TensorProduct
noncomputable section
variable {F V : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V)
    (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
local notation "W" => K ⊗[F] V

attribute [local instance] entries normed
variable (dense : DenseRange (algebraMap F K))
local notation "ι" => inclusion (F := F) (V := V) K
attribute [local instance] multiplication
local notation "s" => involution M K
local notation "r" => real M K
local notation "q" => quadratic M K
include dense


def algebra : letI := conjugation M K dense; Composition K W :=
  letI := conjugation M K dense
  { re := r
    norm := q
    trace := trace M K dense
    norm_eq := norm_eq M K dense
    norm_mul := norm_mul M K dense
    scalar := map_smul (involution M K)
    left := fun x y => (alternative M K dense x y).1
    right := fun x y => (alternative M K dense x y).2 }

def extension : letI := conjugation M K dense
                Extension M (algebra M K dense) (algebraMap F K) :=
  letI := conjugation M K dense
  { «ι» := ι
    one := incl_one K
    conj := fun x => (involution_incl M K x).symm
    mul := incl_mul K }

open NumberField IsDedekindDomain Hermitian
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable [NumberField F]

omit dense in
def completed (v : HeightOneSpectrum (𝓞 F)) : Fiber M v where
  O := (v.adicCompletion F) ⊗[F] V
  ring := entries F V _
  normed := normed _
  conj := conjugation M _ (v.denseRange_algebraMap F)
  N := algebra M _ (v.denseRange_algebraMap F)
  e := extension M _ (v.denseRange_algebraMap F)
  dim := Module.finrank_baseChange.symm

end
end ACSP.Cayley.Composition.Tensor
