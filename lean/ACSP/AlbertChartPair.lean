import ACSP.AlbertLocalProjector
import ACSP.AlbertChartTopology

/-! # Projectors in a nondegenerate quaternionic plane at a finite place -/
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
local notation "G" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "R" => Orthogonal.reflect (form M)

open Matrix Coordinates Topology Filter
open scoped Matrix.Norms.Elementwise
local notation "W" => weights d

include dim nd in
theorem local_chart_hit (N : Subgroup G) [N.Normal] (ax : reflection d S ∈ N)
    {x : Fin 3 → O} {i j k : Fin 3} (all : ∀ l, l = i ∨ l = j ∨ l = k)
    (real : x i = M.re (x i) • (1:O)) (nl : columnLength M W x ≠ 0)
    (nj : M.norm (M.pure (x j)) ≠ 0) (gram : M.pureGram (x j) (x k) ≠ 0) :
    ∃ a ∈ N, (a.val (e 2)).val = projector M W x := by
  let P := M.generators (x j) (x k) nj
  have ha : P.a ≠ 0 := neg_ne_zero.mpr nj
  rw [M.gram_second nj] at gram
  have hb : P.b ≠ 0 := neg_ne_zero.mpr (right_ne_zero_of_mul gram)
  obtain ⟨C,inc,_⟩ := P.doubling dim nd ha hb
  have mem (l : Fin 3) : x l ∈ LinearMap.range C.incl := by
    rw [inc]
    rcases all l with rfl|rfl|rfl
    · exact real.symm ▸ P.scalar_mem (M.re (x l))
    · exact M.first_mem _ _ nj
    exact M.second_mem _ _ nj
  choose z hz using mem
  obtain ⟨y,ny⟩ := local_lengths v C M P.model ha hb _ (div_ne_zero d.ne_zero nl)
  obtain ⟨u,hu⟩ := Local.axis_to_projector (d := d) (S := S) P.model C M x z hz nl y ny
  exact ⟨C.subgroup P.model d S u,local_plane_le v P.model C ha hb N ax ⟨u,rfl⟩,hu⟩

end
end ACSP.Cayley.Double.Corner

