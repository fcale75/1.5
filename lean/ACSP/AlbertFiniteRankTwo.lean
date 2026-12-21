import ACSP.AlbertTwoParameters

/-! # The Albert automorphism group contains a split two-dimensional
torus over every finite completion. -/
namespace ACSP.Cayley.Double.Corner
open Hermitian Arithmetic NumberField IsDedekindDomain Module Entries
open scoped Matrix Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
variable {O : Type} [NormedEntries O] [NormedSpace (v.adicCompletion F) O] [StarRing O]
    [IsScalarTower (v.adicCompletion F) O O] [SMulCommClass (v.adicCompletion F) O O]
    [Nontrivial O] [FiniteDimensional (v.adicCompletion F) O]
    {d : (v.adicCompletion F)ˣ} {S : ScalarStar (v.adicCompletion F) O}
    (M : Composition (v.adicCompletion F) O) (dim : finrank (v.adicCompletion F) O = 8)
    (nd : M.Nondegenerate)

open Local
set_option maxHeartbeats 1600000
include dim nd in
theorem finite_rank_two (d : Kˣ) (S : ScalarStar K O) : Local.twoParameters d S := by
  obtain ⟨P,ha,hb⟩ := split_plane_exists v M dim nd
  obtain ⟨C,_,_⟩ := P.doubling dim nd (ha.symm ▸ one_ne_zero) hb
  exact Local.split_action C P.model d S ha hb

end
end ACSP.Cayley.Double.Corner
