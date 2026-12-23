import ACSP.CentralRestriction
import ACSP.HurwitzInflationLemma

/-!
# Extending an equivariant character through an inflation injection

A choice of representatives gives a cochain with the prescribed
restriction up to a constant. Its boundary is inflated from the
quotient. Correct it there and compare the values on n and 1 to
remove the constant.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable {Q X : Type} [Group Q] [Group X]
    {V : Type} [AddCommGroup V] [Module k V]
    (τ : Q →* V ≃ₗ[k] V)

open CentralRestriction

theorem extend_character (p : X →* Q) (onto : Function.Surjective p) (inj : InjectiveTwo τ p)
    (f : p.ker → V) (add : ∀ x y, f (x*y) = f x + f y)
    (equiv : ∀ x n, f (conjugate p.ker x n) = τ (p x) (f n)) :
    ∃ c, One (τ.comp p) c ∧ ∀ n : p.ker, c n.val = f n := by
  have surj := onto
  choose s hs using surj
  let d (x : X) : p.ker := ⟨x * (s (p x))⁻¹,by simp [MonoidHom.mem_ker,hs]⟩
  let a (g h : Q) : p.ker := ⟨s g * s h * (s (g*h))⁻¹,by simp [MonoidHom.mem_ker,hs]⟩
  let u (x : X) := f (d x)
  let β (g h : Q) := -f (a g h)
  have pull (x y : X) : β (p x) (p y) = boundary (τ.comp p) u x y := by
    have e : d (x*y) = d x * conjugate p.ker (s (p x)) (d y) * a (p x) (p y) := by
      apply Subtype.ext
      simp only [d,a,conjugate,Subgroup.coe_mul,map_mul]
      group
    unfold β boundary u
    rw [e,add,add,equiv,hs,MonoidHom.comp_apply]
    abel
  have coc : Two τ β := by
    intro g h r
    obtain ⟨x,rfl⟩ := onto g
    obtain ⟨y,rfl⟩ := onto h
    obtain ⟨z,rfl⟩ := onto r
    rw [← map_mul,← map_mul,pull,pull,pull,pull]
    exact boundary_two (τ.comp p) u x y z
  obtain ⟨v,hv⟩ := inj β coc ⟨u,pull⟩
  let c (x : X) := u x - v (p x)
  have one : One (τ.comp p) c := by
    intro x y
    have e := (pull x y).symm.trans (hv _ _)
    rw [boundary,boundary,MonoidHom.comp_apply] at e
    unfold c
    rw [map_mul,map_sub,sub_add_sub_comm,MonoidHom.comp_apply]
    exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans
      (sub_eq_sub_iff_add_eq_add.mp e).symm)
  have z : c 1 = 0 := by
    have h := one 1 1
    rw [one_mul,map_one] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  refine ⟨c,one,?_⟩
  intro n
  have e : d n.val = n * d 1 := by
    apply Subtype.ext
    simp only [d,Subgroup.coe_mul,map_one,one_mul,MonoidHom.mem_ker.mp n.property]
  have t : c n.val = f n + c 1 := by
    unfold c u
    rw [e,add,MonoidHom.mem_ker.mp n.property,map_one,add_sub_assoc]
  rw [t,z,add_zero]

end
end ACSP.Hurwitz.Inflation
