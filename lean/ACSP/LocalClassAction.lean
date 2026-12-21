import ACSP.FiniteTranslateSum

/-! # The finite permutation action on a level normalized at one prime -/
namespace ACSP.ClassSet
open Weil DoubleCoset
noncomputable section
variable {A G K : Type} [Group A] [Group G] [Field K]
    {j : G →* A} {Γ V : Subgroup A}
    (normal : ∀ g, j g ∈ Subgroup.normalizer (V : Set A))
local notation "Y" => Classes Γ V → K


def pullClass (Γ V : Subgroup A) (K : Type) [Field K] : (Classes Γ V → K) →ₗ[K] A → K where
  toFun f := f ∘ mk Γ V
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullClass_injective : Function.Injective (pullClass Γ V K) := by
  intro f h eq
  funext c
  have e : f (mk Γ V c.out) = h (mk Γ V c.out) := congrFun eq c.out
  rwa [out_eq'] at e

include normal in
theorem pull_translate (g : G) (f : Y) :
    pullClass Γ V K (translate K Γ V (j g) f) = action K j g (pullClass Γ V K f) :=
  funext (translate_apply (normal g) f)

include normal in
theorem inv_translate (g : G) (f : Y) :
    translate K Γ V (j g⁻¹) (translate K Γ V (j g) f) = f := by
  apply pullClass_injective
  rw [pull_translate normal,pull_translate normal,← LinearEquiv.mul_apply,← map_mul,
    inv_mul_cancel,map_one]
  rfl

def localAction (Γ : Subgroup A) (K : Type) [Field K]
    (normal : ∀ g, j g ∈ Subgroup.normalizer (V : Set A)) :
    G →* (Classes Γ V → K) ≃ₗ[K] (Classes Γ V → K) where
  toFun g := {
    __ := translate K Γ V (j g)
    invFun := translate K Γ V (j g⁻¹)
    left_inv := inv_translate normal g
    right_inv := fun f => by simpa only [inv_inv] using! inv_translate normal g⁻¹ f }
  map_one' := by
    apply LinearEquiv.ext
    intro f
    apply pullClass_injective
    change pullClass Γ V K (translate K Γ V (j 1) f) = pullClass Γ V K f
    rw [pull_translate normal,map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro f
    apply pullClass_injective
    change pullClass Γ V K (translate K Γ V (j (g*h)) f) =
      pullClass Γ V K (translate K Γ V (j g) (translate K Γ V (j h) f))
    rw [pull_translate normal,pull_translate normal,pull_translate normal,map_mul]
    rfl

theorem action_pull (g : G) (f : Y) :
    pullClass Γ V K ((localAction Γ K normal) g f) = action K j g (pullClass Γ V K f) :=
  pull_translate normal _ _

theorem finite_action [Finite (Classes Γ V)] : Finite (localAction Γ K normal).range := by
  let t := localAction Γ K normal
  choose a ha using fun x : t.range => x.property
  let u : t.range → Classes Γ V → Classes Γ V :=
    fun x c => mk Γ V (c.out * j (a x))
  apply Finite.of_injective u
  intro x y h
  apply Subtype.ext
  rw [← ha,← ha]
  apply LinearEquiv.ext
  intro f
  funext c
  exact congrArg f (congrFun h c)

end
end ACSP.ClassSet
