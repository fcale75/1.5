import ACSP.HurwitzCubicSplit

/-!
# The quotient action on characters of the level

Precomposition by inverse conjugation is a left action. Inner
conjugations by the level disappear, so this action descends.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction
noncomputable section
variable {k Q : Type} [Field k] [Group Q] {N : Subgroup H} [N.Normal]

def precompose (k : Type) [Field k] (N : Subgroup H) [N.Normal]
    (g : H) : Module.End k (Space k N) where
  toFun f := AddMonoidHom.mk' (fun n => f (.ofMul (conjugate N g n.toMul))) (by
    intro x y
    have e : conjugate N g (x+y).toMul =
        conjugate N g x.toMul * conjugate N g y.toMul := by
      apply Subtype.ext
      change g*(x.toMul.val*y.toMul.val)*g⁻¹ = (g*x.toMul.val*g⁻¹)*(g*y.toMul.val*g⁻¹)
      group
    rw [e]
    exact map_add f _ _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem precompose_mul (g h : H) (f : Space k N) :
    precompose k N h (precompose k N g f) = precompose k N (g*h) f := by
  apply AddMonoidHom.ext
  intro x
  have e : conjugate N g (conjugate N h x.toMul) = conjugate N (g*h) x.toMul := by
    apply Subtype.ext
    change g*(h*x.toMul.val*h⁻¹)*g⁻¹ = (g*h)*x.toMul.val*(g*h)⁻¹
    group
  exact congrArg (fun n : N => f (.ofMul n)) e

theorem precompose_inner (g : H) (mem : g ∈ N) (f : Space k N) :
    precompose k N g f = f := by
  apply AddMonoidHom.ext
  intro x
  let a := Additive.ofMul (⟨g,mem⟩ : N)
  change f (a + x + -a) = f x
  rw [map_add,map_add,map_neg]
  abel

def action (k : Type) [Field k] (N : Subgroup H) [N.Normal] :
    H →* Space k N ≃ₗ[k] Space k N where
  toFun g := {
    toLinearMap := precompose k N g⁻¹
    invFun := precompose k N g
    left_inv := fun f => by
      change precompose k N g (precompose k N g⁻¹ f) = f
      rw [precompose_mul,inv_mul_cancel,precompose_inner _ N.one_mem]
    right_inv := fun f => by
      change precompose k N g⁻¹ (precompose k N g f) = f
      rw [precompose_mul,mul_inv_cancel,precompose_inner _ N.one_mem] }
  map_one' := by
    apply LinearEquiv.ext
    intro f
    change precompose k N (1 : H)⁻¹ f = f
    rw [inv_one,precompose_inner _ N.one_mem]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro f
    change precompose k N (g*h)⁻¹ f = precompose k N g⁻¹ (precompose k N h⁻¹ f)
    rw [mul_inv_rev,precompose_mul]

theorem action_apply (g : H) (f : Space k N) (n : N) :
    action k N g f (.ofMul (conjugate N g n)) = f (.ofMul n) := by
  change precompose k N g (precompose k N g⁻¹ f) (.ofMul n) = _
  rw [precompose_mul,inv_mul_cancel,precompose_inner _ N.one_mem]

variable (q : H →* Q) (onto : Function.Surjective q) (kernel : q.ker ≤ N)

def descend (k : Type) [Field k] (q : H →* Q) (onto : Function.Surjective q)
    (kernel : q.ker ≤ N) : Q →* Space k N ≃ₗ[k] Space k N :=
  q.liftOfSurjective onto ⟨action k N,by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply LinearEquiv.ext
    intro f
    exact precompose_inner _ (N.inv_mem (kernel hg)) f⟩

theorem descend_apply (g : H) : descend k q onto kernel (q g) = action k N g :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

end
end ACSP.Hurwitz.LevelSpace
