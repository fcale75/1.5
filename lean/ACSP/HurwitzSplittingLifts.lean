import ACSP.HurwitzAxisDefect

/-!
# Lifts preserving a splitting

The product of two compatible lifts is compatible. For fixed g
the difference between two such lifts is invariant under L. This
gives a splitting on any subgroup where compatible lifts exist.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) (ι : L →* G) (β : G → G → V) (d : L → V)

def product (g h : G) (u v : V) := u + ρ g v - β g h

def Compatible (g : G) (u : V) : Prop :=
  ∀ y, ∃ x, g * ι x = ι y * g ∧
    product ρ β g (ι x) u (d x) = product ρ β (ι y) g (d y) u

theorem associative (h : Two ρ β) (g l r : G) (u v w : V) :
    product ρ β (g*l) r (product ρ β g l u v) w =
      product ρ β g (l*r) u (product ρ β l r v w) := by
  unfold product
  rw [map_mul,LinearEquiv.mul_apply,map_sub,map_add]
  have e := h g l r
  rw [show β (g*l) r = β g (l*r) + ρ g (β l r) - β g l from eq_sub_of_add_eq e]
  abel

theorem compatible_mul (h : Two ρ β) {g l : G} {u v : V}
    (hg : Compatible ρ ι β d g u) (hl : Compatible ρ ι β d l v) :
    Compatible ρ ι β d (g*l) (product ρ β g l u v) := by
  intro y
  obtain ⟨t,gt,ut⟩ := hg y
  obtain ⟨x,lx,vx⟩ := hl t
  refine ⟨x,by rw [mul_assoc,lx,← mul_assoc,gt,mul_assoc],?_⟩
  rw [associative ρ β h,lx,vx,← associative ρ β h,gt,ut,associative ρ β h]

theorem compatible_inside (split : ∀ x y, β (ι x) (ι y) = boundary (ρ.comp ι) d x y)
    (l : L) : Compatible ρ ι β d (ι l) (d l) := by
  intro y
  let x := l⁻¹*y*l
  have e : l*x = y*l := by unfold x; group
  refine ⟨x,by rw [← map_mul,← map_mul,e],?_⟩
  have t (a b : L) : product ρ β (ι a) (ι b) (d a) (d b) = d (a*b) := by
    rw [product,split,boundary,MonoidHom.comp_apply]
    abel
  rw [t,t,e]

theorem unique (inj : Function.Injective ι) (no : NoFixed (ρ.comp ι)) {g : G} {u v : V}
    (hu : Compatible ρ ι β d g u) (hv : Compatible ρ ι β d g v) : u = v := by
  apply sub_eq_zero.mp
  apply no
  intro y
  obtain ⟨x,hx,ex⟩ := hu y
  obtain ⟨z,hz,ez⟩ := hv y
  obtain rfl := inj (mul_left_cancel (hx.trans hz.symm))
  have e := congrArg₂ (fun a b : V => a-b) ex ez
  unfold product at e
  simp only [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,add_sub_add_right_eq_sub] at e
  rw [MonoidHom.comp_apply,map_sub]
  exact e.symm

theorem extend_splitting (h : Two ρ β) (inj : Function.Injective ι)
    (no : NoFixed (ρ.comp ι)) (U : Subgroup G) (S : Submodule k V)
    (lifts : ∀ g : U, ∃ u ∈ S, Compatible ρ ι β d g.val u) :
    ∃ f : U → V, (∀ g, f g ∈ S) ∧
      ∀ x y, β x.val y.val = boundary (ρ.comp U.subtype) f x y := by
  choose f mf hf using lifts
  refine ⟨f,mf,?_⟩
  intro x y
  have e := unique ρ ι β d inj no (compatible_mul ρ ι β d h (hf x) (hf y)) (hf (x*y))
  change f x + ρ x.val (f y) - β x.val y.val = f (x*y) at e
  change _ = f x + ρ x.val (f y) - f (x*y)
  rw [← e]
  abel

end
end ACSP.Hurwitz.Inflation
