import ACSP.HurwitzDefect

/-!
# Restriction to a direct factor

A left inverse for the differences in the first factor, commuting
with the second, makes the restriction to the second factor of
every positive-degree class zero in degrees one and two. Only these
two degrees are needed here.
-/
namespace ACSP.Hurwitz.ProductCohomology
open Module
noncomputable section

variable {A B k V : Type} [Group A] [Group B] [Field k] [AddCommGroup V] [Module k V]
    (ρ : A × B →* V ≃ₗ[k] V)

def left : A →* A × B := MonoidHom.inl A B
def right : B →* A × B := MonoidHom.inr A B

theorem decompose (a : A) (b : B) : left a * right b = (a,b) := by
  change (a*1,1*b) = _
  simp

theorem commute (a : A) (b : B) : left a * right b = right b * left a := by
  change (a*1,1*b) = (1*a,b*1)
  simp

structure Retraction where
  R : (A → V) →ₗ[k] V
  recover : ∀ v : V, R (fun a => diff ρ (left a) v) = v
  equiv : ∀ (b : B) (x : A → V), R (fun a => ρ (right b) (x a)) = ρ (right b) (R x)

def NoFixed {D : Type} [Group D] (σ : D →* V ≃ₗ[k] V) : Prop :=
  ∀ v : V, (∀ g, σ g v = v) → v = 0

def FirstZero {D : Type} [Group D] (σ : D →* V ≃ₗ[k] V) : Prop :=
  ∀ f, One σ f → ∃ v, ∀ g, f g = diff σ g v

def SecondZero {D : Type} [Group D] (σ : D →* V ≃ₗ[k] V) : Prop :=
  ∀ β, Two σ β → ∃ d, ∀ g h, β g h = boundary σ d g h

theorem no_fixed (q : Retraction ρ) : NoFixed ρ := by
  intro v h
  have e : (fun a => diff ρ (left a) v) = (0 : A → V) := by
    funext a
    exact sub_eq_zero.mpr (h _)
  rw [← q.recover v,e,map_zero]

theorem restrict_one (q : Retraction ρ) {f : A × B → V} (h : One ρ f) (b : B) :
    f (right b) = diff ρ (right b) (q.R (fun a => f (left a))) := by
  have e (a : A) : diff ρ (left a) (f (right b)) = diff ρ (right b) (f (left a)) := by
    have t := h (left a) (right b)
    rw [commute,h] at t
    unfold diff
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using t.symm)
  have t := q.recover (f (right b))
  simp_rw [e] at t
  let x : A → V := fun a => f (left a)
  have u : (fun a : A => diff ρ (right b) (f (left a))) =
      (fun a => ρ (right b) (x a)) - x := rfl
  rw [u,map_sub,q.equiv] at t
  exact t.symm

theorem first_zero (q : Retraction ρ) (fix : NoFixed (ρ.comp right)) : FirstZero ρ := by
  intro f h
  let v := q.R (fun a => f (left a))
  refine ⟨v,?_⟩
  have g (x y : A × B) : diff ρ (x*y) v = diff ρ x v + ρ x (diff ρ y v) := by
    simp only [diff,map_mul,LinearEquiv.mul_apply,map_sub]
    abel
  let d (x : A × B) := f x - diff ρ x v
  have hd : One ρ d := by
    intro x y
    unfold d
    rw [h x y,g,map_sub,sub_add_sub_comm]
  have z (b : B) : d (right b) = 0 := sub_eq_zero.mpr (restrict_one ρ q h b)
  rintro ⟨a,b⟩
  apply sub_eq_zero.mp
  change d (a,b) = 0
  rw [← decompose,hd _ _,z,map_zero,add_zero]
  apply fix
  intro t
  have u := hd (left a) (right t)
  rw [commute,hd _ _,z,map_zero,add_zero,zero_add] at u
  exact u

theorem restrict_two (q : Retraction ρ) {β : A × B → A × B → V} (h : Two ρ β) :
    ∃ d : B → V, ∀ b c, β (right b) (right c) = boundary (ρ.comp right) d b c := by
  let D (b : B) (a : A) := defect β (left a) (right b)
  refine ⟨fun b => q.R (D b),?_⟩
  intro b c
  have e : D b + (fun a => ρ (right b) (D c a)) - D (b*c) =
      (fun a => diff ρ (left a) (β (right b) (right c))) := by
    funext a
    simp only [D,Pi.sub_apply,Pi.add_apply,map_mul]
    exact defect_second ρ h (commute a b) (commute a c)
  have t := congrArg q.R e
  rw [map_sub,map_add,q.equiv,q.recover] at t
  exact t.symm

end
end ACSP.Hurwitz.ProductCohomology
