import ACSP.HurwitzPlaneGenerators

/-!
# Conjugating a system of lifts

If a normalizes a subgroup, the two orders of multiplying by a
differ by a cochain on the subgroup. After correcting by the two
splittings this is a one-cocycle.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) {β : G → G → V}

def crossing (β : G → G → V) (a x u : G) := β a x - β u a

theorem crossing_identity (h : Two ρ β) {a x y u v : G}
    (ax : a*x = u*a) (ay : a*y = v*a) :
    crossing β a x u + ρ u (crossing β a y v) - crossing β a (x*y) (u*v)
      = ρ a (β x y) - β u v := by
  have s := h a x y
  have t := h u a y
  have r := h u v a
  rw [ax] at s
  rw [ay] at t
  unfold crossing
  rw [map_sub]
  calc
    _ = (β (u*a) y + β a x - (β a (x*y) + ρ a (β x y))) -
        (β (u*a) y + β u a - (β u (v*a) + ρ u (β a y))) +
        (β (u*v) a + β u v - (β u (v*a) + ρ u (β v a))) +
        (ρ a (β x y) - β u v) := by abel
    _ = _ := by rw [s,t,r]; abel

variable (ι : L →* G) (a : G) (σ : L →* L)
    (conj : ∀ x, a * ι (σ x) = ι x * a)

def difference (β : G → G → V) (d : L → V) (x : L) :=
  ρ a (d (σ x)) - d x - crossing β a (ι (σ x)) (ι x)

include conj in
theorem conjugate_one (h : Two ρ β) {d : L → V}
    (hd : ∀ x y, β (ι x) (ι y) = boundary (ρ.comp ι) d x y) :
    One (ρ.comp ι) (difference ρ ι a σ β d) := by
  intro x y
  have e := crossing_identity ρ h (conj x) (conj y)
  rw [← map_mul,← map_mul,hd,hd,boundary,boundary,MonoidHom.comp_apply,MonoidHom.comp_apply,
    map_sub,map_add,← LinearEquiv.mul_apply,← map_mul ρ,conj,map_mul ρ,LinearEquiv.mul_apply] at e
  unfold difference
  rw [map_mul σ,MonoidHom.comp_apply,map_sub,map_sub]
  have q := sub_eq_iff_eq_add.mp e
  rw [show crossing β a (ι (σ x * σ y)) (ι (x*y)) =
    crossing β a (ι (σ x)) (ι x) + ρ (ι x) (crossing β a (ι (σ y)) (ι y)) -
      (ρ a (d (σ x)) + ρ (ι x) (ρ a (d (σ y))) - ρ a (d (σ x * σ y)) -
      (d x + ρ (ι x) (d y) - d (x*y))) from by rw [q,add_sub_cancel_left,map_mul σ,map_mul ι x y]]
  abel

end
end ACSP.Hurwitz.Inflation
