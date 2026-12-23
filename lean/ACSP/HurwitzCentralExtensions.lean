import ACSP.HurwitzInvariants

/-! # From the splitting of finite central extensions to coboundaries -/
namespace ACSP.Hurwitz.Multiplier
open groupCohomology
noncomputable section
variable {G : Type} [Group G]

/-- The finite central extension form of the multiplier input. -/
def Splits (G : Type) [Group G] : Prop :=
  ∀ (E : Type) [Group E] [Finite E] (p : E →* G), Function.Surjective p →
    p.ker ≤ Subgroup.center E → ∃ s : G →* E, ∀ g, p (s g) = g

variable {A : Type} [AddCommGroup A]

theorem Splits.coboundary [Finite G] [Finite A] (h : Splits G) (f : G → G → A)
    (law : ∀ g l r, f (g*l) r + f g l = f l r + f g (l*r)) :
    ∃ u : G → A, ∀ g l, u l - u (g*l) + u g = f g l := by
  have left (g : G) : f 1 g = f 1 1 := by
    have e := law 1 1 g
    simpa only [one_mul,add_right_inj] using e.symm
  have right (g : G) : f g 1 = f 1 1 := by
    have e := law g 1 1
    simpa only [mul_one,add_left_inj] using e
  let : Group (G × A) := {
    mul := fun x y => (x.1*y.1,x.2+y.2+f x.1 y.1)
    one := (1,-f 1 1)
    inv := fun x => (x.1⁻¹,-f 1 1-x.2-f x.1⁻¹ x.1)
    mul_assoc := by
      rintro ⟨g,a⟩ ⟨l,b⟩ ⟨r,c⟩
      apply Prod.ext
      · exact mul_assoc g l r
      change a+b+f g l+c+f (g*l) r = a+(b+c+f l r)+f g (l*r)
      rw [show a+b+f g l+c+f (g*l) r = a+b+c+(f (g*l) r+f g l) by abel,law]
      abel
    one_mul := by
      rintro ⟨g,a⟩
      exact Prod.ext (one_mul g) (show -f 1 1 + a + f 1 g = a by rw [left g]; abel)
    mul_one := by
      rintro ⟨g,a⟩
      exact Prod.ext (mul_one g) (show a + -f 1 1 + f g 1 = a by rw [right g]; abel)
    inv_mul_cancel := by
      rintro ⟨g,a⟩
      exact Prod.ext (inv_mul_cancel g)
        (show -f 1 1-a-f g⁻¹ g+a+f g⁻¹ g = -f 1 1 by abel) }
  let p : (G × A) →* G := ⟨⟨Prod.fst,rfl⟩,fun _ _ => rfl⟩
  have cent : p.ker ≤ Subgroup.center (G × A) := by
    rintro ⟨g,a⟩ e
    change g = 1 at e
    subst g
    apply Subgroup.mem_center_iff.mpr
    rintro ⟨l,b⟩
    apply Prod.ext
    · exact (mul_one l).trans (one_mul l).symm
    change b+a+f l 1 = a+b+f 1 l
    rw [left,right,add_comm b]
  obtain ⟨s,sec⟩ := h _ p (fun g => ⟨(g,0),rfl⟩) cent
  refine ⟨fun g => -(s g).2,fun g l => ?_⟩
  have e : (s (g*l)).2 = (s g).2+(s l).2+f (p (s g)) (p (s l)) :=
    congrArg Prod.snd (map_mul s g l)
  change -(s l).2 - -(s (g*l)).2 + -(s g).2 = _
  rw [e,sec,sec]
  abel

end
end ACSP.Hurwitz.Multiplier
