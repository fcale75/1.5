import ACSP.AlbertLocalRotation

/-! # The stabilizer of the third diagonal idempotent at a finite place -/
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
theorem local_stabilizer (N : Subgroup G) [N.Normal] (ax : reflection d S ∈ N)
    (g : G) (fix : g.val (e 2) = e 2) : g ∈ N := by
  obtain ⟨P,ha,hb⟩ := initial_plane v M dim nd
  obtain ⟨C,_,nc⟩ := P.doubling dim nd ha hb
  let Q := fun t : Module.End K (K × O) =>
    ∀ a : G, (∀ x, a.val (block d S x) = block d S (t x)) → a ∈ N
  suffices h : Q (action M g) from h g (action_eq M g fix)
  refine Orthogonal.fix_nondegenerate (form M) (form_symm M) (cornerSpace C)
    (corner_lengths C M (local_lengths v C M P.model ha hb)) Q ?_
    (corner_regular C M nd) ?_ _ (action_form M g fix)
  · intro t x y nx eq ih a act
    obtain ⟨r,hr,rot⟩ := local_rotation v M dim nd N ax y x (eq.trans_ne nx) eq.symm
    have h := ih (r*a) (fun u => by
      change r.val (a.val (block d S u)) = _
      rw [act,rot]
      rfl)
    exact (N.mul_mem_cancel_left hr).mp h
  intro t full a act
  obtain ⟨u,rfl⟩ := Local.five_stabilizer C P.model M ha hb nc a
    (fun x hx => by rw [act,Orthogonal.mem_fixed.mp (full hx)])
  exact local_plane_le v P.model C ha hb N ax ⟨u,rfl⟩

end
end ACSP.Cayley.Double.Corner
