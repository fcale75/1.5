import ACSP.DihedralThetaWeights

/-! # If a lifted automorphism fixes x and carries y to y+z, then x and z pair trivially -/
namespace ACSP.Arithmetic.Dihedral.OddTheta
open Inversion
noncomputable section
variable {k V T M : Type} [Field k] [AddCommGroup V] [Module k V] [Group T]
    [AddCommGroup M] {p : ℕ} (D : OddTheta p k V T M) [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem commute_transfer {x y a b : T} (h : Commute x y)
    (hx : D.E.q x = D.E.q a) (hy : D.E.q y = D.E.q b) : Commute a b := by
  obtain ⟨c,rfl⟩ := D.E.compare hx.symm
  obtain ⟨d,rfl⟩ := D.E.compare hy.symm
  exact (D.E.central c _).mul_left ((D.E.central d _).symm.mul_right h)

variable {g : V ≃ₗ[k] V} {u : M → M} (f : D.LiftOver g u)

include f in
theorem additive (x y : M) : u (x+y) = u x + u y := by
  have a := f.proj (D.lift x * D.lift y)
  rw [map_mul,map_mul,f.proj,f.proj,map_mul,D.over,D.over] at a
  exact Multiplicative.ofAdd.injective a.symm

variable [Nontrivial V]

include f in
theorem factor_covariant (x y : M) : D.factor (u x) (u y) = D.factor x y := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have h := congrArg g (D.law.mul x y v)
  rw [D.transport f,D.transport f,D.law.mul,map_smul,D.transport f,D.additive f] at h
  have nz : D.W (u x + u y) (g v) ≠ 0 :=
    (map_ne_zero_iff _ (D.W _).injective).mpr ((map_ne_zero_iff _ g.injective).mpr hv)
  exact Units.ext (smul_left_injective k nz h)

include f in
theorem shear_commute {x y z : M} (fix : u x = x) (move : u y = y + z) :
    Commute (D.lift x) (D.lift z) := by
  have h := D.factor_covariant f x y
  have l := D.factor_covariant f y x
  rw [fix,move] at h l
  have eq : Theta.weight D.factor {x} (y+z) = Theta.weight D.factor {x} y := by
    funext a
    obtain ⟨a,ha⟩ := a
    change a = x at ha
    subst a
    simp only [Theta.weight,h,l]
  apply D.commute_transfer (D.same_weight {x} eq x rfl) rfl
  rw [map_mul,map_inv,D.over,D.over,D.over]
  apply Multiplicative.toAdd.injective
  simp

end
end ACSP.Arithmetic.Dihedral.OddTheta
