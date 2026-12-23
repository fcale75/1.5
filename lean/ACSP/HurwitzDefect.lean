import ACSP.HurwitzModule

/-!
# A commutation identity for two-cocycles

When a commutes with b and c, the difference D(a,b) of the two
orders of evaluation has coboundary (a−1)β(b,c) in the second
variable. This gives a direct proof of the low degree vanishing
needed for the three coordinate planes.
-/
namespace ACSP.Hurwitz.ProductCohomology
open Module
noncomputable section

variable {G k V : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V)

def Two (β : G → G → V) : Prop :=
  ∀ x y z, β (x*y) z + β x y = β x (y*z) + ρ x (β y z)

def One (f : G → V) : Prop :=
  ∀ x y, f (x*y) = f x + ρ x (f y)

def boundary (d : G → V) (g h : G) : V := d g + ρ g (d h) - d (g*h)

def defect (β : G → G → V) (a b : G) : V := β a b - β b a

def diff (a : G) (x : V) : V := ρ a x - x

theorem boundary_two (d : G → V) : Two ρ (boundary ρ d) := by
  intro x y z
  simp only [boundary,mul_assoc,map_sub,map_add,map_mul,LinearEquiv.mul_apply]
  abel

theorem subtract {β : G → G → V} (h : Two ρ β) (d : G → V) :
    Two ρ (fun x y => β x y - boundary ρ d x y) := by
  intro x y z
  rw [map_sub,sub_add_sub_comm,h x y z,boundary_two ρ d x y z]
  exact (sub_add_sub_comm _ _ _ _).symm

theorem defect_second {β : G → G → V} (h : Two ρ β) {a b c : G}
    (ab : a*b = b*a) (ac : a*c = c*a) :
    defect β a b + ρ b (defect β a c) - defect β a (b*c) = diff ρ a (β b c) := by
  have x := h a b c
  have y := h b a c
  have z := h b c a
  rw [ab] at x
  rw [ac] at y
  unfold defect diff
  rw [map_sub]
  calc
    _ = (β (a*b) c + β a b - (β a (b*c) + ρ a (β b c))) -
        (β (b*a) c + β b a - (β b (a*c) + ρ b (β a c))) +
        (β (b*c) a + β b c - (β b (c*a) + ρ b (β c a))) +
        (ρ a (β b c) - β b c) := by rw [ab,ac]; abel
    _ = _ := by rw [ab,ac,x,y,z]; abel

theorem defect_first {β : G → G → V} (h : Two ρ β) {a b c : G}
    (ac : a*c = c*a) (bc : b*c = c*b) :
    defect β a c + ρ a (defect β b c) - defect β (a*b) c = -diff ρ c (β a b) := by
  rw [← defect_second ρ h ac.symm bc.symm]
  unfold defect
  rw [map_sub,map_sub]
  abel

theorem defect_boundary (d : G → V) {a b : G} (ab : a*b = b*a) :
    defect (boundary ρ d) a b = diff ρ a (d b) - diff ρ b (d a) := by
  unfold defect boundary diff
  rw [ab]
  abel

end
end ACSP.Hurwitz.ProductCohomology
