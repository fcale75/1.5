import ACSP.IsotropicGeneration
import ACSP.NormAxis

/-!
# Generation by isotropic transvections

Correct the columns of an isometry one by one, fixing each previously
corrected column. This works for any isotropic diagonal form over a
quaternion division algebra of characteristic zero.
-/
namespace ACSP.Hermitian.Isotropic
open Module QuaternionModel
noncomputable section
variable {F I D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
local notation "H" => B.hermitian d
local notation "b" => Pi.basisFun D I

theorem nondeg : Nondeg (H) := by
  intro z hz
  funext i
  have h : (H).h z ((b) i) = 0 := by rw [Form.symm,hz,star_zero]
  rw [pair_axis] at h
  exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero (algebraMap F D)).mpr (d i).ne_zero)

variable [CharZero D] {B d}

theorem generate (iso : ∃ z, (H).h z z = 0 ∧ z ≠ 0)
    {S : Subgroup (H).group} (all : All S) : S = ⊤ := by
  have correct (A : Finset I) (g : (H).group) :
      ∃ k ∈ S, ∀ i ∈ A, k.val (g.val ((b) i)) = (b) i := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1,S.one_mem,by simp⟩
    | @insert i A hi ih =>
      obtain ⟨k,hk,ek⟩ := ih
      let f := k*g
      have nz : (H).h ((b) i) ((b) i) ≠ 0 := by
        rw [pair_axis,Pi.basisFun_apply,Pi.single_eq_same,one_mul]
        exact (map_ne_zero (algebraMap F D)).mpr (d i).ne_zero
      obtain ⟨m,hm,fm,em⟩ := carry_one (nondeg B d) (pureFactor B) all iso
        (f.property ((b) i) ((b) i)) nz
      refine ⟨m*k,S.mul_mem hm hk,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact em
      have ne : i ≠ j := fun eq => hi (eq.symm ▸ hj)
      have ji : (H).h ((b) j) ((b) i) = 0 := by
        rw [pair_axis,Pi.basisFun_apply,Pi.single_eq_of_ne ne,zero_mul]
      have fj : f.val ((b) j) = (b) j := ek j hj
      have jf := f.property ((b) j) ((b) i)
      rw [fj,ji] at jf
      rw [Subgroup.coe_mul,LinearEquiv.mul_apply,ek _ hj,fm _ jf ji]
  apply top_unique
  intro g _
  obtain ⟨k,hk,e⟩ := correct Finset.univ g
  have id : k * g = 1 := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply (b).ext
    exact fun i => e i (Finset.mem_univ _)
  rw [eq_inv_of_mul_eq_one_right id]
  exact S.inv_mem hk

end
end ACSP.Hermitian.Isotropic
