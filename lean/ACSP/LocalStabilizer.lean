import ACSP.LocalIsometryTopology

/-!
# Compact open stabilizers

For a compact open set of coefficients containing zero and one,
the stabilizer of its Cartesian power is compact open. At the primes
where the coefficients form a ring, this is equivalent to integrality
of the entries of the matrix and its inverse.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology
noncomputable section
variable {K D I : Type} [Field K] [Ring D] [StarRing D] [Algebra K D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel K D) (d : I → Kˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "e" => Pi.basisFun D I

namespace LocalIsometry

variable (U : Set D)

def vectors (I : Type) (U : Set D) : Set (I → D) := {x | ∀ i, x i ∈ U}

def stabilizer : Subgroup G where
  carrier := {g | Set.MapsTo (act g) (vectors I U) (vectors I U) ∧
    Set.MapsTo (act g⁻¹) (vectors I U) (vectors I U)}
  one_mem' := by rw [Set.mem_ofPred_eq,inv_one]; exact ⟨fun _ h => h,fun _ h => h⟩
  mul_mem' := by
    intro g h a b
    rw [Set.mem_ofPred_eq,mul_inv_rev]
    exact ⟨a.1.comp b.1,b.2.comp a.2⟩
  inv_mem' := by
    intro g a
    rw [Set.mem_ofPred_eq,inv_inv]
    exact ⟨a.2,a.1⟩

variable (zero : (0 : D) ∈ U) (one : (1 : D) ∈ U)
include zero one in
theorem entries {g : G} (h : Set.MapsTo (act g) (vectors I U) (vectors I U)) :
    ∀ i j, rows g i j ∈ U := by
  intro i j
  refine h (x := e i) ?_ j
  intro k
  rw [Pi.basisFun_apply,Pi.single_apply]
  split <;> assumption

include zero one in
theorem integral_iff (add : ∀ x ∈ U, ∀ y ∈ U, x+y ∈ U)
    (mul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U) (g : G) :
    g ∈ stabilizer B d U ↔ (∀ i j, rows g i j ∈ U) ∧ (∀ i j, rows g⁻¹ i j ∈ U) := by
  have iff (a : G) : Set.MapsTo (act a) (vectors I U) (vectors I U) ↔ ∀ i j, rows a i j ∈ U := by
    refine ⟨entries B d U zero one,?_⟩
    intro hm x hx j
    rw [← evaluate_rows,evaluate_apply]
    exact Finset.sum_induction _ (· ∈ U) (fun x y a b => add x a y b) zero
      (fun i _ => mul _ (hx i) _ (hm i j))
  exact and_congr (iff g) (iff g⁻¹)

variable [TopologicalSpace D] [IsTopologicalRing D] [ContinuousStar D] [T2Space D]
variable (op : IsOpen U) (cp : IsCompact U)

omit [Ring D] [StarRing D] [DecidableEq I] [IsTopologicalRing D] [T2Space D] [ContinuousStar D] in
include op in
theorem vectors_open : IsOpen (vectors I U) := by
  simp only [vectors,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => op.preimage (continuous_apply i)

omit [Ring D] [StarRing D] [DecidableEq I] [IsTopologicalRing D] [T2Space D] [ContinuousStar D] [Fintype I] in
include cp in
theorem vectors_compact : IsCompact (vectors I U) :=
  isCompact_pi_infinite (s := fun _ : I => U) (fun _ => cp)

omit [T2Space D] in
include op cp in
theorem stabilizer_open : IsOpen (stabilizer B d U : Set G) := by
  let L := vectors I U
  have h : IsOpen {g : G | Set.MapsTo (act g) L L} := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have ct := (vectors_open (I := I) U op).preimage (action B d)
    obtain ⟨A,W,oa,_,a,w,aw⟩ := generalized_tube_lemma (isCompact_singleton (x := g))
      (vectors_compact (I := I) U cp) ct (by
        rintro ⟨k,x⟩ ⟨h,hx⟩
        change k = g at h
        subst k
        exact hg hx)
    exact Filter.mem_of_superset (oa.mem_nhds (a rfl))
      fun k hk x hx => aw (show (k,x) ∈ A ×ˢ W from ⟨hk,w hx⟩)
  exact h.inter (h.preimage continuous_inv)

def level (op : IsOpen U) (cp : IsCompact U) : OpenSubgroup G :=
  ⟨stabilizer B d U,stabilizer_open B d U op cp⟩

include zero one op cp in
theorem level_compact : CompactSpace (level B d U op cp) := by
  apply isCompact_iff_compactSpace.mp
  have l := vectors_compact (I := I) U cp
  have c := (closed B d).isCompact_preimage (vectors_compact (I := I) _ l)
  apply c.of_isClosed_subset (level B d U op cp).isClosed
  intro g hg
  exact entries B d U zero one hg.1

end LocalIsometry
end
end ACSP.Arithmetic
