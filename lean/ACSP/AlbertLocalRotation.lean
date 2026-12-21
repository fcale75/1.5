import ACSP.OctonionNeighbor
import ACSP.AlbertLocalPlanes

/-! # Lifting pairs of reflections through two quaternionic subgroups -/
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

include dim nd in
theorem plane_rotation (N : Subgroup G) [N.Normal] (ax : reflection d S ∈ N)
    {x y : K × O} (nx : form M x x ≠ 0) (eq : form M y y = form M x x)
    (plane : M.commonPlane x.2 y.2) :
    ∃ a ∈ N, ∀ z, a.val (block d S z) = block d S (R x (R y z)) := by
  obtain ⟨P,ha,hb,mx,my⟩ := plane
  obtain ⟨C,inc,_⟩ := P.doubling dim nd ha hb
  obtain ⟨u,act⟩ := rotate_block (d := d) (S := S) C M P.model x y
    (by rw [inc]; exact mx) (by rw [inc]; exact my) nx eq
  exact ⟨C.subgroup P.model d S u,local_plane_le v P.model C ha hb N ax ⟨u,rfl⟩,act⟩

include dim nd in
theorem initial_plane :
    ∃ P : M.Pair, P.a ≠ 0 ∧ P.b ≠ 0 := by
  obtain ⟨x,n⟩ := M.nonzero_pure_norm dim nd
  rw [M.polar_self] at n
  have nx : M.pure x ≠ 0 := by
    intro h
    apply n
    rw [h]
    simpa using M.norm_smul 0 0
  obtain ⟨y,h⟩ := M.nonzero_gram dim nd nx
  rw [M.gram_second n] at h
  exact ⟨M.generators x y n,neg_ne_zero.mpr n,neg_ne_zero.mpr (right_ne_zero_of_mul h)⟩

include dim nd in
theorem local_rotation (N : Subgroup G) [N.Normal] (ax : reflection d S ∈ N)
    (x y : K × O) (nx : form M x x ≠ 0) (eq : form M y y = form M x x) :
    ∃ a ∈ N, ∀ z, a.val (block d S z) = block d S (R x (R y z)) := by
  obtain ⟨P,ha,hb⟩ := initial_plane v M dim nd
  obtain ⟨C,_,_⟩ := P.doubling dim nd ha hb
  have start : ∃ z, M.norm z = form M x x - 1 := by
    by_cases h : form M x x - 1 = 0
    · exact ⟨0,by rw [h]; simpa using M.norm_smul 0 0⟩
    obtain ⟨a,he⟩ := local_lengths v C M P.model ha hb _ h
    exact ⟨_,he⟩
  obtain ⟨z,⟨c,len⟩,xz,yz⟩ := M.common_neighbor dim nd x.2 y.2 (form M x x) start
  let u : K × O := (c,z)
  have hu : form M u u = form M x x := (form_self M u).trans len
  obtain ⟨a,ma,act⟩ := plane_rotation v M dim nd N ax nx hu xz
  obtain ⟨b,mb,bct⟩ := plane_rotation v M dim nd N ax (eq.trans_ne nx) (hu.trans eq.symm) yz
  refine ⟨a*b⁻¹,N.mul_mem ma (N.inv_mem mb),fun t => ?_⟩
  have bu : b.val (block d S (R u (R y t))) = block d S t := by
    rw [bct,Orthogonal.reflect_twice _ (hu.trans_ne nx),Orthogonal.reflect_twice _ (eq.trans_ne nx)]
  change a.val (b.val.symm (block d S t)) = _
  rw [b.val.symm_apply_eq.mpr bu.symm,act,Orthogonal.reflect_twice _ (hu.trans_ne nx)]

end
end ACSP.Cayley.Double.Corner
