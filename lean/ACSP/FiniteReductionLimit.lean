import ACSP.IntegralKernelChange

/-! # Congruence completion from arbitrary finite reduction maps

The integer points need not be given by a matrix representation. -/
namespace ACSP.Arithmetic.Principal
open Levels CategoryTheory ProfiniteGrp.ProfiniteCompletion
noncomputable section

structure Reductions (Γ : Type) [Group Γ] where
  level : ℕ+ → FiniteIndexNormalSubgroup Γ
  refine_level : ∀ {m n : ℕ+}, n ∣ m → level m ≤ level n

namespace Reductions
variable {Γ : Type} [Group Γ] (A : Reductions Γ) {m n : ℕ+}

abbrev residueGroup (n : ℕ+) := ↥((diagram (GrpCat.of Γ)).obj (A.level n))

def reduceTo (h : n ∣ m) : residueGroup A m →* residueGroup A n :=
  ((diagram (GrpCat.of Γ)).map (homOfLE (A.refine_level h))).hom.toMonoidHom

def inverseLimit : Subgroup (∀ n : ℕ+, residueGroup A n) where
  carrier := {x | ∀ (m n : ℕ+) (h : n ∣ m), reduceTo A h (x m) = x n}
  one_mem' _ _ h := map_one (reduceTo A h)
  mul_mem' := by
    intro x y a b i j h
    rw [Pi.mul_apply,Pi.mul_apply,map_mul,a i j h,b i j h]
  inv_mem' := by
    intro x a i j h
    rw [Pi.inv_apply,Pi.inv_apply,map_inv,a i j h]

def projection : Hat Γ →* inverseLimit A where
  toFun x := ⟨fun n => x.val (A.level n),fun _ _ h =>
    x.property (homOfLE (A.refine_level h))⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem projection_continuous : Continuous (projection A) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => (continuous_apply (A.level n)).comp continuous_subtype_val

theorem mem_kernel (x : Hat Γ) :
    x ∈ (projection A).ker ↔ ∀ j, x.val (A.level j) = 1 := by
  rw [MonoidHom.mem_ker,Subtype.ext_iff,funext_iff]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem projection_surjective : Function.Surjective (projection A) := by
  intro y
  let S (j : ℕ+) := {x : Hat Γ | x.val (A.level j) = y.val j}
  have cl (j : ℕ+) : IsClosed (S j) :=
    by
    have c : Continuous (fun x : Hat Γ => (x.val (A.level j) : residueGroup A j)) :=
      (continuous_apply (A.level j)).comp continuous_subtype_val
    exact isClosed_eq c continuous_const
  have fin (s : Finset ℕ+) : (Set.univ ∩ ⋂ j ∈ s, S j).Nonempty := by
    let r := ∏ j ∈ s, j
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (A.level r).toSubgroup (y.val r)
    refine ⟨inclusion Γ g,Set.mem_univ _,Set.mem_iInter₂.mpr ?_⟩
    intro j hj
    have d : j ∣ r := Finset.dvd_prod_of_mem id hj
    have eq := y.property r j d
    change (QuotientGroup.mk' (A.level r).toSubgroup g : residueGroup A r) = y.val r at hg
    rw [← hg] at eq
    exact eq
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty S cl fin
  exact ⟨x,Subtype.ext (funext fun j => Set.mem_iInter.mp hx j)⟩

def identitySet (n : ℕ+) : Set (Hat Γ) := {x | x.val (A.level n) = 1}

set_option backward.isDefEq.respectTransparency false in
theorem clopen (n : ℕ+) : IsClopen (A.identitySet n) := by
  let Q := (diagram (GrpCat.of Γ)).obj (A.level n)
  have : DiscreteTopology Q := ⟨rfl⟩
  have c : Continuous (fun x : Hat Γ => (x.val (A.level n) : Q)) :=
    (continuous_apply _).comp continuous_subtype_val
  exact (isClopen_discrete ({1} : Set Q)).preimage c

theorem integral (n : ℕ+) (x : Γ) :
    inclusion Γ x ∈ A.identitySet n ↔ x ∈ (A.level n).toSubgroup :=
  QuotientGroup.eq_one_iff x

end Reductions
end
end ACSP.Arithmetic.Principal

