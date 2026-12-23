import ACSP.HurwitzInverseRows

/-!
# Extending a character through the cubic quotient

The level N is the kernel of both the cubic and the projective
maps. For a coefficient module on which the cubic factor acts
trivially, transfer extends an equivariant character to the
kernel of the projective map. Cubing determines the extension.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Words CentralRestriction
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

namespace Reduction
variable (R : Reduction N G)

omit [N.Normal] in
theorem onto_projective : Function.Surjective R.p := by
  intro a
  obtain ⟨g,h⟩ := R.onto (1,a)
  exact ⟨g,congrArg Prod.snd h⟩

omit [N.Normal] in
theorem kernel_inclusion : N ≤ R.p.ker :=
  fun _ h => MonoidHom.mem_ker.mpr ((R.mem _).mp h).2

omit [N.Normal] in
def cubed (x : R.p.ker) : N :=
  ⟨x.val^3,(R.mem _).mpr (by
    rw [map_pow,map_pow,MonoidHom.mem_ker.mp x.property,one_pow]
    exact ⟨(show ∀ a : C₃, a^3 = 1 by decide) _,rfl⟩)⟩

variable {V : Type} [AddCommGroup V] [Module k V] [CharP k 2]
    (τ : G →* V ≃ₗ[k] V)
    (f : N → V) (add : ∀ x y, f (x*y) = f x + f y)
    (act : ∀ g x, f (conjugate N g x) = τ (R.p g) (f x))

omit [N.Normal] in
include add k in
theorem cube_value (x : N) : f (x^3) = f x := by
  rw [pow_succ,sq,add,add,← two_smul k,CharTwo.two_eq_zero,zero_smul,zero_add]

include add act in
theorem transfer_add :
    ∃ F : R.p.ker → V, (∀ x y, F (x*y) = F x + F y) ∧
      ∀ n : N, F (Subgroup.inclusion R.kernel_inclusion n) = f n := by
  have sur (c : C₃) : ∃ g, cubic g = c ∧ R.p g = 1 := by
    obtain ⟨g,h⟩ := R.onto (c,1)
    exact ⟨g,congrArg Prod.fst h,congrArg Prod.snd h⟩
  choose s hs ks using sur
  let d (x : R.p.ker) (c : C₃) : N :=
    ⟨(s (cubic x.val * c))⁻¹ * x.val * s c,(R.mem _).mpr (by
      simp only [map_mul,map_inv,hs,ks,MonoidHom.mem_ker.mp x.property]
      constructor <;> group)⟩
  have mul (x y : R.p.ker) (c : C₃) :
      d (x*y) c = d x (cubic y.val*c) * d y c := by
    apply Subtype.ext
    simp only [d,Subgroup.coe_mul,map_mul,mul_assoc]
    group
  refine ⟨fun x => ∑ c, f (d x c),fun x y => ?_,fun n => ?_⟩
  · simp only [mul,add,Finset.sum_add_distrib]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft (cubic y.val)) _ _ (fun _ => rfl)
  have eq (c : C₃) : d (Subgroup.inclusion R.kernel_inclusion n) c =
      conjugate N (s c)⁻¹ n := by
    apply Subtype.ext
    change (s (cubic n.val * c))⁻¹ * n.val * s c = (s c)⁻¹ * n.val * ((s c)⁻¹)⁻¹
    rw [((R.mem _).mp n.property).1,one_mul,inv_inv]
  simp only [eq,act,map_inv,ks,inv_one,map_one,Finset.sum_const,Finset.card_univ]
  rw [show Fintype.card C₃ = 3 by decide,show (3 : ℕ) = 2+1 by decide,
    add_smul,one_smul,two_smul,← two_smul k,CharTwo.two_eq_zero,zero_smul,zero_add]
  rfl

end Reduction
end
end ACSP.Hurwitz.LevelSpace
