import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Automorphisms of the theta group fixing the scalars and the quotient

On points over a test ring, the quotient map need not be surjective.
We use exactness only at the middle term.
-/
namespace ACSP.Inversion
noncomputable section

structure ThetaExtension (R T K : Type) [CommRing R] [Group T] [Group K] where
  scalar : Rˣ →* T
  inj : Function.Injective scalar
  central : ∀ a x, Commute (scalar a) x
  q : T →* K
  exactness : ∀ x, q x = 1 ↔ ∃ a, scalar a = x

namespace ThetaExtension
variable {R T K S U L : Type} [CommRing R] [Group T] [Group K] [CommRing S] [Group U] [Group L]

structure OverIdentity (E : ThetaExtension R T K) where
  act : T →* T
  fix : ∀ r, act (E.scalar r) = E.scalar r
  over : ∀ x, E.q (act x) = E.q x

namespace OverIdentity
variable {E : ThetaExtension R T K} {F : ThetaExtension S U L} (u : E.OverIdentity)

private theorem exists_defect (x : T) : ∃ a, E.scalar a = u.act x * x⁻¹ :=
  (E.exactness _).mp (by rw [map_mul, map_inv, u.over, mul_inv_cancel])

def defect (x : T) : Rˣ := (u.exists_defect x).choose

theorem act_eq (x : T) : u.act x = E.scalar (u.defect x) * x := by
  rw [defect, (u.exists_defect x).choose_spec, inv_mul_cancel_right]

theorem defect_mul (x y : T) : u.defect (x * y) = u.defect x * u.defect y := by
  apply E.inj
  apply mul_right_cancel (b := x * y)
  rw [← u.act_eq, map_mul, u.act_eq x, u.act_eq y, map_mul,
    mul_assoc, ← mul_assoc x, (E.central _ x).symm.eq, mul_assoc, mul_assoc]

theorem defect_eq {x y : T} (h : E.q x = E.q y) : u.defect x = u.defect y := by
  obtain ⟨a,ha⟩ := (E.exactness (x * y⁻¹)).mp (by rw [map_mul, map_inv, h, mul_inv_cancel])
  have e : x = E.scalar a * y := by rw [ha, inv_mul_cancel_right]
  apply E.inj
  apply mul_right_cancel (b := x)
  rw [← u.act_eq, e, map_mul, u.fix, u.act_eq y, ← mul_assoc, (E.central a _).eq, mul_assoc]

theorem natural (v : F.OverIdentity) (i : R →* S) (f : T →* U)
    (sc : ∀ r, f (E.scalar r) = F.scalar (Units.map i r))
    (compat : ∀ x, f (u.act x) = v.act (f x)) (x : T) :
    i (u.defect x).val = (v.defect (f x)).val := by
  suffices Units.map i (u.defect x) = v.defect (f x) from congrArg Units.val this
  apply F.inj
  apply mul_right_cancel (b := f x)
  rw [← sc, ← map_mul, ← u.act_eq, compat, ← v.act_eq]

end OverIdentity
end ThetaExtension
end
end ACSP.Inversion
