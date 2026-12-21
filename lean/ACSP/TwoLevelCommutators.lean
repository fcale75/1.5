import ACSP.ArithmeticLevel

/-! # Approximating a common local element by two different commutators

Approximate the same element in the derived groups at two open levels.
Their quotient can be taken arbitrarily close to one, although a given
rational character distinguishes the two approximations.
-/
namespace ACSP.Arithmetic.Dihedral
open Topology Levels
open scoped commutatorElement
noncomputable section
variable {S A : Type} [Group S] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {δ : S →* A}

theorem dense_derived (d : DenseRange δ) :
    commutator A ≤ ((commutator S).map δ).topologicalClosure := by
  let K := ((commutator S).map δ).topologicalClosure
  have cl : IsClosed (K : Set A) := Subgroup.isClosed_topologicalClosure _
  rw [commutator_def]
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  refine d.induction_on (p := fun a => ⁅a,y⁆ ∈ K) x
    (cl.preimage (show Continuous (fun a => ⁅a,y⁆) by
      simp only [commutatorElement_def]; fun_prop)) ?_
  intro u
  refine d.induction_on (p := fun b => ⁅δ u,b⁆ ∈ K) y
    (cl.preimage (show Continuous (fun b => ⁅δ u,b⁆) by
      simp only [commutatorElement_def]; fun_prop)) ?_
  intro v
  exact Subgroup.le_topologicalClosure _ ⟨⁅u,v⁆,Subgroup.commutator_mem_commutator
    (Subgroup.mem_top _) (Subgroup.mem_top _),map_commutatorElement _ _ _⟩

theorem approximate_derived (d : DenseRange δ) (P : OpenSubgroup A)
    (t : P.toSubgroup) (ht : t ∈ commutator P.toSubgroup)
    (O : Set A) (op : IsOpen O) (mem : t.val ∈ O) :
    ∃ x : lattice δ P, x ∈ commutator (lattice δ P) ∧ δ x.val ∈ O := by
  have h := dense_derived (dense_atLevel d P.isOpen) ht
  obtain ⟨_,good,x,hx,rfl⟩ := mem_closure_iff.mp h _
    (op.preimage continuous_subtype_val) mem
  exact ⟨x,hx,good⟩

variable {B : Type} [CommGroup B] {P Q : OpenSubgroup A} {t : A}

theorem two_level_witness (d : DenseRange δ)
    (hp : t ∈ P) (hq : t ∈ Q)
    (dp : (⟨t,hp⟩ : P.toSubgroup) ∈ commutator P.toSubgroup)
    (dq : (⟨t,hq⟩ : Q.toSubgroup) ∈ commutator Q.toSubgroup)
    (χ : lattice δ P →* B)
    (O : Set A) (op : IsOpen O) (mem : t ∈ O)
    (moves : ∀ x : lattice δ Q, x ∈ commutator (lattice δ Q) → δ x.val ∈ O →
      ∀ hx : x.val ∈ lattice δ P, χ ⟨x.val,hx⟩ ≠ 1)
    (V : Set A) (ov : IsOpen V) (one : 1 ∈ V) :
    ∃ z : lattice δ P, δ z.val ∈ V ∧ χ z ≠ 1 := by
  have first : IsOpen {x | x*t⁻¹ ∈ V} := ov.preimage (continuous_id.mul continuous_const)
  obtain ⟨x,hx,good,px,small⟩ := approximate_derived d Q _ dq _
    (op.inter (P.isOpen.inter first)) ⟨mem,hp,show t*t⁻¹ ∈ V by simpa using one⟩
  have second : IsOpen {y | δ x.val * y⁻¹ ∈ V} :=
    ov.preimage (continuous_const.mul continuous_id.inv)
  obtain ⟨y,hy,sub⟩ := approximate_derived d P _ dp _ second small
  let w : lattice δ P := ⟨x.val,px⟩
  have kill : χ y = 1 := Abelianization.commutator_subset_ker χ hy
  refine ⟨w*y⁻¹,?_,?_⟩
  · rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv]
    exact sub
  rw [map_mul,map_inv,kill,inv_one,mul_one]
  exact moves x hx good px

end
end ACSP.Arithmetic.Dihedral
