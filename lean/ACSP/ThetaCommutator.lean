import ACSP.ThetaDefect

/-!
# Multiplication in the second argument of the theta pairing

The scalar in xy = a yx exists as soon as the two images commute.
It is unchanged on multiplying y by a scalar. These two facts
suffice over any test ring, even if some points do not lift.
-/
namespace ACSP.Inversion.ThetaExtension
noncomputable section
variable {R S T K U L : Type} [CommRing R] [CommRing S] [Group T] [Group K] [Group U] [Group L]
    (E : ThetaExtension R T K) {F : ThetaExtension S U L}

theorem scalar_difference {x y : T} (h : E.q x = E.q y) :
    ∃ a, x = E.scalar a * y := by
  obtain ⟨a,e⟩ := (E.exactness (x*y⁻¹)).mp (by rw [map_mul,map_inv,h,mul_inv_cancel])
  exact ⟨a,by rw [e,inv_mul_cancel_right]⟩

theorem commutes_up_to {x y : T} (h : Commute (E.q x) (E.q y)) :
    ∃ a, x*y = E.scalar a * (y*x) :=
  E.scalar_difference (by rw [map_mul,map_mul,h.eq])

theorem scalar_unique {x y : T} {a b : Rˣ}
    (h : x*y = E.scalar a * (y*x)) (h' : x*y = E.scalar b * (y*x)) : a = b :=
  E.inj (mul_right_cancel (h.symm.trans h'))

theorem scalar_product {x y z : T} {a b : Rˣ}
    (h : x*y = E.scalar a * (y*x)) (g : x*z = E.scalar b * (z*x)) :
    x*(y*z) = E.scalar (a*b) * (y*z*x) := by
  rw [← mul_assoc,h,mul_assoc,mul_assoc y,g,← mul_assoc y,
    (E.central b y).symm.eq,map_mul,mul_assoc,mul_assoc,mul_assoc]

theorem scalar_change {x y z : T} {a : Rˣ}
    (h : x*y = E.scalar a * (y*x)) (eq : E.q z = E.q y) :
    x*z = E.scalar a * (z*x) := by
  obtain ⟨b,rfl⟩ := E.scalar_difference eq
  rw [← mul_assoc,(E.central b x).symm.eq,mul_assoc,h,← mul_assoc,
    (E.central b _).eq,mul_assoc,mul_assoc]

theorem base_equal (i : R →* S) (f : T →* U)
    (scalar : ∀ a, f (E.scalar a) = F.scalar (Units.map i a)) {x y : T}
    (eq : E.q x = E.q y) : F.q (f x) = F.q (f y) := by
  obtain ⟨b,rfl⟩ := E.scalar_difference eq
  have one : F.q (F.scalar (Units.map i b)) = 1 := (F.exactness _).mpr ⟨_,rfl⟩
  rw [map_mul,scalar,map_mul,one,one_mul]

end
end ACSP.Inversion.ThetaExtension
