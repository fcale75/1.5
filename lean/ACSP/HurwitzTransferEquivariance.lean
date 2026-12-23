import ACSP.HurwitzCubicTransfer

/-!
# Equivariance of the extension and untwisted exclusion

On the group of index three over N, a homomorphism in
characteristic two is determined by its values on cubes.
This gives equivariance without any special choice of lifts.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Words CentralRestriction
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

namespace Reduction
variable (R : Reduction N G)

variable {V : Type} [AddCommGroup V] [Module k V] [CharP k 2]
    (τ : G →* V ≃ₗ[k] V)
    (f : N → V) (add : ∀ x y, f (x*y) = f x + f y)
    (act : ∀ g x, f (conjugate N g x) = τ (R.p g) (f x))


include add act in
theorem extend_cubic :
    ∃ F : R.p.ker → V, (∀ x y, F (x*y) = F x + F y) ∧
      (∀ g x, F (conjugate R.p.ker g x) = τ (R.p g) (F x)) ∧
      ∀ n : N, F (Subgroup.inclusion R.kernel_inclusion n) = f n := by
  obtain ⟨F,m,h⟩ := R.transfer_add τ f add act
  have val (x : R.p.ker) : F x = f (R.cubed x) := by
    rw [← h]
    exact (cube_value (k := k) F m x).symm
  refine ⟨F,m,?_,h⟩
  intro g x
  have eq : R.cubed (conjugate R.p.ker g x) = conjugate N g (R.cubed x) := by
    apply Subtype.ext
    change (g*x.val*g⁻¹)^3 = g*x.val^3*g⁻¹
    simp only [pow_succ,pow_zero]
    group
  rw [val,eq,act,val]

open LevelCharacters Presentation Inflation

theorem exclude_level [FiniteDimensional k V] (inf : InjectiveTwo τ R.p)
    {Y : Rep.{0} k H} (j : V →ₗ[k] Y) (inj : Function.Injective j)
    (eq : ∀ g x, j (τ (R.p g) x) = Y.ρ g (j x))
    (triv : ∀ n : R.p.ker, ∀ y : Y, Y.ρ n.val y = y)
    (all : ∀ c : H → Y, (∀ g h, c (g*h) = Y.ρ g (c h) + c g) →
      ∃ y, ∀ g, c g = Y.ρ g y - y) :
    Subsingleton (maps (R.coefficients τ 1) N) := by
  have := R.coefficients_finite τ 1
  apply no_maps
  have zero (u : equivariant (R.coefficients τ 1) N) : u = 0 := by
    let c : N → V := u.val
    have comm (g : H) (x : N) : c (conjugate N g x) = τ (R.p g) (c x) := by
      have e := u.property.2 g x
      change c (conjugate N g x) = (1 : k) • τ (R.p g) (c x) at e
      rwa [one_smul] at e
    obtain ⟨F,a,h,r⟩ := R.extend_cubic τ c u.property.1 comm
    apply Subtype.ext
    funext n
    change c n = 0
    rw [← r]
    obtain ⟨d,hd,ext⟩ := extend_character τ R.p R.onto_projective inf F a h
    obtain ⟨y,pr⟩ := all (fun g => j (d g)) (by
      intro g l
      rw [hd g l,map_add,MonoidHom.comp_apply,eq,add_comm])
    let w := Subgroup.inclusion R.kernel_inclusion n
    change F w = 0
    apply inj
    rw [← ext,pr,triv,sub_self,map_zero]
  exact ⟨fun u v => (zero u).trans (zero v).symm⟩

end Reduction
end
end ACSP.Hurwitz.LevelSpace
