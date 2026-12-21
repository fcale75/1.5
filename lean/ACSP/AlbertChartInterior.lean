import ACSP.AlbertChartColumn
import ACSP.OctonionColumn

/-! # A relative neighborhood in the orbit of the normal subgroup -/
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

set_option maxHeartbeats 420000 in
include dim nd in
theorem local_interior (N : Subgroup G) [N.Normal] (ax : reflection d S ∈ N)
    (p : J) {i j k : Fin 3} (all : ∀ l, l = i ∨ l = j ∨ l = k)
    (ni : M.re (p.val i i) ≠ 0) (nj : M.norm (M.pure (p.val j i)) ≠ 0)
    (gram : M.pureGram (p.val j i) (p.val k i) ≠ 0) :
    ∀ᶠ t in 𝓝 p, ∀ b : G, b.val (e 2) = t → ∃ c ∈ N, c.val (e 2) = t := by
  have ct (l : Fin 3) : Continuous (fun t : J => t.val l i) := by
    have a : Continuous (fun t : J => (t.val : Mat O)) := continuous_subtype_val
    exact (continuous_apply i).comp ((continuous_apply l).comp a)
  have ci : Continuous (fun t : J => M.re (t.val i i)) := M.re_continuous.comp (ct i)
  have cj : Continuous (fun t : J => M.norm (M.pure (t.val j i))) :=
    M.norm_continuous.comp (M.imaginary.continuous_of_finiteDimensional.comp (ct j))
  have cg : Continuous (fun t : J => M.pureGram (t.val j i) (t.val k i)) :=
    M.pair_gram_continuous (ct j) (ct k)
  have ai := (ci.continuousAt (x := p)).eventually_ne ni
  have aj := (cj.continuousAt (x := p)).eventually_ne nj
  have ag := (cg.continuousAt (x := p)).eventually_ne gram
  apply (ai.and (aj.and ag)).mono
  rintro t ⟨hi,hj,hg⟩ b rfl
  obtain ⟨nl,pr⟩ := local_chart_column v M b i hi
  obtain ⟨c,hc,eq⟩ := local_chart_hit v M dim nd N ax (x := fun l => (b.val (e 2)).val l i) all
    (scalar_entry M (b.val (e 2)) i) nl hj hg
  exact ⟨c,hc,Subtype.ext (eq.trans pr)⟩

end
end ACSP.Cayley.Double.Corner

