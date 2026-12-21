import ACSP.AlbertPlaneCenter

/-! # A displacement in a quaternionic plane for a proper normal subgroup -/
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
theorem proper_diagonal (N : Subgroup G) [N.Normal] (proper : N ≠ ⊤)
    (n : G) (hn : n ∈ N)
    {D : Type} [Ring D] [StarRing D] [Algebra K D]
    (B : QuaternionModel K D) (C : Coordinates K D O)
    (ha : B.a ≠ 0) (hb : B.b ≠ 0)
    (mem : ∀ i j, (n.val (e 2)).val i j ∈ LinearMap.range C.incl) :
    (n.val (e 2)).val 0 0 = (n.val (e 2)).val 1 1 := by
  let p := n.val (e 2)
  let Q := C.first p.val
  have eq : C.join Q 0 = p.val := C.in_plane mem
  have herm := hermitian_iff.mp ((C.split_iff).mp p.property).1
  have pp : p.val * p.val = p.val :=
    congrArg Subtype.val ((n.property (e 2)).symm.trans (congrArg n.val axis_sq))
  have sqQ : Q * Q = Q := C.first_idempotent eq pp
  have trQ : tr B Q = 1 :=
    (C.first_trace_eq B (scalar_entry M p)).trans (local_axis_trace v M n)
  let f := C.subgroup B d S
  let s := (coordinate_sign 2 : G)
  have lift : f (reflect herm sqQ) = n*s*n⁻¹ := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    rw [show f = C.subgroup B d S from rfl,C.subgroup_reflection B herm trQ sqQ,eq]
    exact (conjugate_coordinate 2 n x).symm
  have kin : reflect herm sqQ * (reflect last_form last_sq)⁻¹ ∈ N.comap f := by
    rw [Subgroup.mem_comap,map_mul,map_inv,lift,show f (reflect last_form last_sq) = s from last_sign B C]
    rw [mul_assoc n s,mul_assoc n]
    exact N.mul_mem hn (Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ (N.inv_mem hn) s)
  rcases local_plane_normal v B ha hb d (N.comap f) inferInstance with le|full
  · have diag := central_diagonal B herm sqQ (le kin)
    change p.val 0 0 = p.val 1 1
    rw [← eq]
    exact congrArg C.incl diag
  have ax : f (axis d) ∈ N := show axis d ∈ N.comap f by rw [full]; trivial
  rw [show f = C.subgroup B d S from rfl,C.unique_axis B (reflection_axis d S)] at ax
  exact (proper (local_reflection_generates v M dim nd N ax)).elim

end
end ACSP.Cayley.Double.Corner

