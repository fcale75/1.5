import ACSP.EvaluationClass
import ACSP.CharacterLimit

/-!
# The action on the evaluation sequence

The action can be taken on a direct limit under odd isogenies.
A linear choice of lifts and a retraction onto k give linear
functionals on all classes. On fixed classes the functionals are
independent of both choices and compute the connecting character.
-/
namespace ACSP.Inversion
open scoped Classical
noncomputable section
variable {R k M Z : Type} [Group R] [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}

structure Action (D : Evaluation k M Z) (R : Type) [Group R] where
  Δ : Subgroup R
  middle : Δ →* M ≃ₗ[k] M
  classes : Δ →* Z ≃ₗ[k] Z
  rigid : ∀ g a, middle g (D.ι a) = D.ι a
  over : ∀ g w, D.π (middle g w) = classes g (D.π w)

namespace Action

def lift (D : Evaluation k M Z) : Z →ₗ[k] M :=
  (D.π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr D.surj)).choose

theorem lifted (D : Evaluation k M Z) (z : Z) : D.π (lift D z) = z :=
  LinearMap.congr_fun
    (D.π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr D.surj)).choose_spec z

def retract (D : Evaluation k M Z) : M →ₗ[k] k :=
  (D.ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr D.inj)).choose

theorem retracted (D : Evaluation k M Z) (a : k) : retract D (D.ι a) = a :=
  LinearMap.congr_fun
    (D.ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr D.inj)).choose_spec a

variable (A : Action D R)

def value (g : R) : Z →ₗ[k] k :=
  if h : g ∈ A.Δ then
    (retract D).comp (((A.middle ⟨g,h⟩).toLinearMap - LinearMap.id).comp (lift D))
  else 0

theorem computes {g : A.Δ} {z : Z} {a : k}
    (e : D.Value (A.middle g).toLinearMap z a) : A.value g.val z = a := by
  rw [value,dite_eq_left g.property]
  change retract D (A.middle g (lift D z) - lift D z) = a
  exact (congrArg (retract D) (e.lift (A.rigid g) (lifted D z))).trans (retracted D a)

theorem on_fixed {g : A.Δ} {z : Z} (fix : A.classes g z = z) :
    D.Value (A.middle g).toLinearMap z (A.value g.val z) := by
  obtain ⟨a,e⟩ := D.exists_value (s := (A.middle g).toLinearMap)
    (z := z) (fun w hw => by rw [LinearEquiv.coe_coe,A.over,hw,fix])
  rw [A.computes e]
  exact e

theorem conjugate (g a : A.Δ) (z : Z) (fix : A.classes (a⁻¹*g*a) z = z) :
    A.value g.val (A.classes a z) = A.value (a.val⁻¹*g.val*a.val) z := by
  apply A.computes (g := g)
  apply (A.on_fixed fix).pullback (A.middle a).toLinearMap (A.classes a).toLinearMap
    (A.rigid a) _ (A.over a)
  intro w
  change A.middle a (A.middle (a⁻¹*g*a) w) = A.middle g (A.middle a w)
  rw [← LinearEquiv.mul_apply,← map_mul,← LinearEquiv.mul_apply,← map_mul]
  group

def character (W : Subgroup R) (le : W ≤ A.Δ) (z : Z)
    (fix : ∀ g : W, A.classes (Subgroup.inclusion le g) z = z) : W →* Multiplicative k where
  toFun g := .ofAdd (A.value g.val z)
  map_one' := by
    refine congrArg Multiplicative.ofAdd (a₂ := (0:k)) ?_
    apply A.computes (g := 1)
    exact ⟨lift D z,lifted D z,by simp⟩
  map_mul' g h := by
    rw [← ofAdd_add]
    apply congrArg Multiplicative.ofAdd
    let a := Subgroup.inclusion le g
    let b := Subgroup.inclusion le h
    have x := (A.on_fixed (fix g)).lift (A.rigid a) (lifted D z)
    have y := (A.on_fixed (fix h)).lift (A.rigid b) (lifted D z)
    apply A.computes (g := a*b)
    refine ⟨lift D z,lifted D z,?_⟩
    change A.middle (a*b) (lift D z) - lift D z = D.ι (A.value a.val z + A.value b.val z)
    change A.middle a (lift D z) - lift D z = D.ι (A.value a.val z) at x
    change A.middle b (lift D z) - lift D z = D.ι (A.value b.val z) at y
    rw [map_mul,LinearEquiv.mul_apply,sub_eq_iff_eq_add.mp y,map_add,A.rigid,
      sub_eq_iff_eq_add.mp x,map_add]
    abel

end Action
end
end ACSP.Inversion
