import ACSP.DiagonalForm

/-!
# Transporting the isometry group along a semilinear isometry

Both coefficient algebras may have zero divisors. This is used
when the scalar extension of a quaternion algebra is split.
-/
namespace ACSP.Hermitian.Form
noncomputable section

variable {D E V W : Type} [Ring D] [Ring E] [StarRing D] [StarRing E]
    [AddCommGroup V] [Module D V] [AddCommGroup W] [Module E W]
    {H : Form D V} {L : Form E W}

structure Semilinear (H : Form D V) (L : Form E W) where
  scalar : D ≃+* E
  move : V ≃+ W
  mul : ∀ a x, move (a • x) = scalar a • move x
  pair : ∀ x y, L.h (move x) (move y) = scalar (H.h x y)

namespace Semilinear
variable (e : Semilinear H L)

def inverse : Semilinear L H where
  scalar := e.scalar.symm
  move := e.move.symm
  mul a x := by
    apply e.move.injective
    rw [AddEquiv.apply_symm_apply,e.mul,RingEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  pair x y := by
    apply e.scalar.injective
    rw [← e.pair,RingEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

def action (g : H.group) : W ≃ₗ[E] W where
  toFun y := e.move (g.val (e.move.symm y))
  invFun y := e.move (g.val.symm (e.move.symm y))
  left_inv := by intro y; simp
  right_inv := by intro y; simp
  map_add' := by intros; simp
  map_smul' a y := by
    obtain ⟨b,rfl⟩ := e.scalar.surjective a
    obtain ⟨x,rfl⟩ := e.move.surjective y
    rw [← e.mul,AddEquiv.symm_apply_apply,map_smul,e.mul,AddEquiv.symm_apply_apply]
    rfl

def send (g : H.group) : L.group := by
  refine ⟨e.action g,?_⟩
  intro x y
  change L.h (e.move (g.val (e.move.symm x))) (e.move (g.val (e.move.symm y))) = _
  rw [e.pair,g.property,← e.pair,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

theorem send_apply (g : H.group) (x : V) : (e.send g).val (e.move x) = e.move (g.val x) := by
  change e.move (g.val (e.move.symm (e.move x))) = _
  rw [AddEquiv.symm_apply_apply]

theorem undo (g : H.group) : e.inverse.send (e.send g) = g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change e.move.symm ((e.send g).val (e.move x)) = _
  rw [e.send_apply,AddEquiv.symm_apply_apply]

def equiv : H.group ≃* L.group where
  toFun := e.send
  invFun := e.inverse.send
  left_inv := e.undo
  right_inv := e.inverse.undo
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := e.move.surjective y
    change (e.send (g*h)).val (e.move x) = (e.send g).val ((e.send h).val (e.move x))
    rw [e.send_apply,e.send_apply,e.send_apply]
    rfl

end Semilinear
end
end ACSP.Hermitian.Form
