import ACSP.IntegerKernel

/-! # The inverse limit of the principal congruence quotients -/
namespace ACSP.Arithmetic.Principal
open Levels CategoryTheory ProfiniteGrp.ProfiniteCompletion
noncomputable section
variable {Γ T : Type} [Group Γ] [Fintype T] [DecidableEq T]
    (A : Γ →* Module.End ℤ (T → ℤ)) {m n : ℕ+}

theorem refine_level (h : n ∣ m) : subgroup A m ≤ subgroup A n := by
  intro g hg
  apply (test A n g).mpr
  intro j
  obtain ⟨y,hy⟩ := (test A m g).mp hg j
  obtain ⟨a,ha⟩ := PNat.dvd_iff.mp h
  exact ⟨a • y,by rw [hy,ha,mul_smul]⟩

abbrev residueGroup (n : ℕ+) := ↥((diagram (GrpCat.of Γ)).obj (subgroup A n))

def reduceTo (h : n ∣ m) : residueGroup A m →* residueGroup A n :=
  ((diagram (GrpCat.of Γ)).map (homOfLE (refine_level A h))).hom.toMonoidHom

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
  toFun x := ⟨fun n => x.val (subgroup A n),fun _ _ h =>
    x.property (homOfLE (refine_level A h))⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem projection_continuous : Continuous (projection A) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => (continuous_apply (subgroup A n)).comp continuous_subtype_val

theorem projection_kernel : (projection A).ker = kernel A := by
  apply Subgroup.ext
  intro x
  rw [MonoidHom.mem_ker,Subtype.ext_iff,funext_iff]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem projection_surjective : Function.Surjective (projection A) := by
  intro y
  let S (j : ℕ+) := {x : Hat Γ | x.val (subgroup A j) = y.val j}
  have cl (j : ℕ+) : IsClosed (S j) :=
    by
    have c : Continuous (fun x : Hat Γ => (x.val (subgroup A j) : residueGroup A j)) :=
      (continuous_apply (subgroup A j)).comp continuous_subtype_val
    exact isClosed_eq c continuous_const
  have fin (s : Finset ℕ+) : (Set.univ ∩ ⋂ j ∈ s, S j).Nonempty := by
    let r := ∏ j ∈ s, j
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (subgroup A r).toSubgroup (y.val r)
    refine ⟨inclusion Γ g,Set.mem_univ _,Set.mem_iInter₂.mpr ?_⟩
    intro j hj
    have d : j ∣ r := Finset.dvd_prod_of_mem id hj
    have eq := y.property r j d
    change (QuotientGroup.mk' (subgroup A r).toSubgroup g : residueGroup A r) = y.val r at hg
    rw [← hg] at eq
    exact eq
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty S cl fin
  exact ⟨x,Subtype.ext (funext fun j => Set.mem_iInter.mp hx j)⟩

end
end ACSP.Arithmetic.Principal
