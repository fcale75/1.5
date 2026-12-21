import ACSP.AlbertOrbitInterior

/-! # The reflection normally generates the local Albert group -/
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

set_option maxHeartbeats 1500000 in
include dim nd in
theorem local_reflection_generates (N : Subgroup G) [N.Normal] (ax : reflection d S ∈ N) :
    N = ⊤ := by
  obtain ⟨a,_,_,interior⟩ := local_orbit_dense v M dim nd N ax 1 (p := fun _ => True)
    (Eventually.of_forall fun _ => trivial)
  apply top_unique
  intro g _
  have ct : Continuous (fun t : J => g.val.symm t) := g.val.symm.continuous_of_finiteDimensional
  have near : Tendsto (fun t : J => g.val.symm t)
      (𝓝 ((g*a).val (e 2))) (𝓝 (a.val (e 2))) := by
    change Tendsto (fun t : J => g.val.symm t) (𝓝 (g.val (a.val (e 2)))) (𝓝 (a.val (e 2)))
    simpa only [LinearEquiv.symm_apply_apply] using ct.tendsto (g.val (a.val (e 2)))
  obtain ⟨c,hc,hit,_⟩ := local_orbit_dense v M dim nd N ax (g*a) (near.eventually interior)
  obtain ⟨n,hn,eq⟩ := hit (g⁻¹*c) rfl
  have fix : (c⁻¹*g*n).val (e 2) = e 2 := by
    change c.val.symm (g.val (n.val (e 2))) = _
    change n.val (e 2) = g.val.symm (c.val (e 2)) at eq
    rw [eq,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  have h := local_stabilizer v M dim nd N ax _ fix
  exact (N.mul_mem_cancel_left (N.inv_mem hc)).mp ((N.mul_mem_cancel_right hn).mp h)

end
end ACSP.Cayley.Double.Corner

