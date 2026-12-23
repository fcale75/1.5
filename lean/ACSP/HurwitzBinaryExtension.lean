import ACSP.HurwitzEvenCochains
import ACSP.HurwitzOddTransfer
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-! # Central extensions by the additive group of a field of characteristic two -/
namespace ACSP.Hurwitz.Multiplier
open Inflation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L] {k : Type} [Field k] [CharP k 2]

structure Extension (p : E →* G) (k : Type) [Field k] where
  sur : Function.Surjective p
  z : k → E
  add : ∀ a b, z (a + b) = z a * z b
  inj : Function.Injective z
  central : ∀ a x, Commute (z a) x
  ker : ∀ x, p x = 1 ↔ ∃ a, z a = x

def Lifts (p : E →* G) (f : L →* G) : Prop :=
  ∃ s : L →* E, ∀ x, p (s x) = f x

namespace Extension
variable {p : E →* G} (X : Extension p k)

omit [CharP k 2] in
theorem zero : X.z 0 = 1 :=
  mul_left_cancel ((X.add 0 0).symm.trans (by rw [add_zero,mul_one]))

omit [CharP k 2] in
theorem proj (a : k) : p (X.z a) = 1 := (X.ker _).mpr ⟨a,rfl⟩

omit [CharP k 2] in
theorem shift (a b : k) (x y : E) :
    X.z (a+b) * (x*y) = X.z a * x * (X.z b * y) := by
  rw [X.add,mul_assoc,mul_assoc,(X.central b x).left_comm]

omit [CharP k 2] in
theorem offset {x y : E} (h : p x = p y) : ∃ a, X.z a * x = y := by
  obtain ⟨a,eq⟩ := (X.ker (y*x⁻¹)).mp (by rw [map_mul,map_inv,h,mul_inv_cancel])
  exact ⟨a,by rw [eq,inv_mul_cancel_right]⟩

include X in
theorem square_eq {x y : E} (h : p x = p y) : x*x = y*y := by
  obtain ⟨a,e⟩ := X.offset h
  rw [← e,← X.shift,CharTwo.add_self_eq_zero,X.zero,one_mul]

include X in
omit [CharP k 2] in
theorem unique (no : NoAdd L k) {s t : L →* E}
    (h : ∀ x, p (s x) = p (t x)) : s = t := by
  choose a ha using fun x => X.offset (h x)
  have add (x y) : a (x*y) = a x + a y := by
    apply X.inj
    apply mul_right_cancel (b := s (x*y))
    rw [ha,map_mul,map_mul,X.shift,ha,ha]
  ext x
  have e := ha x
  rwa [no a add x,X.zero,one_mul] at e

include X in
omit [CharP k 2] in
theorem commutes (no : NoAdd L k) (s : L →* E) {y : E}
    (h : ∀ x, Commute (p y) (p (s x))) (x : L) : Commute y (s x) := by
  have eq : (MulAut.conj y).toMonoidHom.comp s = s := by
    apply X.unique no
    intro l
    change p (y * s l * y⁻¹) = _
    rw [map_mul,map_mul,map_inv,(h l).eq,mul_inv_cancel_right]
  exact (mul_inv_eq_iff_eq_mul.mp
    (show y * s x * y⁻¹ = s x from DFunLike.congr_fun eq x))

end Extension
end
end ACSP.Hurwitz.Multiplier
