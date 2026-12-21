import ACSP.AlbertNormalFixed

/-! # The local normal subgroup theorem for the octonionic Albert group -/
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
theorem local_normal : CentralOrFull G := by
  intro N hN
  by_cases full : N = ⊤
  · exact Or.inr full
  left
  let Z := Subgroup.centralizer (N : Set G)
  have nz : Z.Normal := inferInstance
  have third : (coordinate_sign 2 : G) ∈ Z := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro n hn
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change n.val (signAction (e 2) x) = signAction (e 2) (n.val x)
    rw [signAction_map,proper_fixed v M dim nd N full n hn]
  obtain ⟨g,hg⟩ := move_third_to_first (d := d) (S := S) v M dim nd
  have eq : g * coordinate_sign 2 * g⁻¹ = reflection d S := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    rw [conjugate_coordinate,hg]
    exact ((reflection_axis d S) x).symm
  have first := nz.conj_mem _ third g
  rw [eq] at first
  have all := local_reflection_generates v M dim nd Z first
  intro n hn
  apply Subgroup.mem_center_iff.mpr
  intro x
  have hx : x ∈ Z := by rw [all]; trivial
  exact (Subgroup.mem_centralizer_iff.mp hx n hn).symm

end
end ACSP.Cayley.Double.Corner

