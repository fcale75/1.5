import ACSP.DihedralOddTheta

/-! # Distinct weights on an isotropic complement

If two representatives have equal weights, the quotient of their
lifts commutes with the lifts of both summands, hence is central.
-/
namespace ACSP.Arithmetic.Dihedral
open Inversion
noncomputable section
variable {k V Γ : Type} [Field k] [AddCommGroup V] [Module k V] [Group Γ]
variable {p : ℕ} {T M : Type} [Group T] [AddCommGroup M]
namespace OddTheta
variable (D : OddTheta p k V T M) [IsAlgClosed k]

def PerfectPairing : Prop := ∀ t : T, (∀ u : T, Commute t u) → D.E.q t = 1

def Isotropic (R : Set M) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, Commute (D.lift x) (D.lift y)

theorem exchange (x y : M) :
    D.lift x * D.lift y = D.E.scalar (D.factor x y / D.factor y x) * (D.lift y * D.lift x) := by
  rw [(D.difference y x).choose_spec,← mul_assoc,← map_mul]
  change _ = D.E.scalar (D.factor x y / D.factor y x * D.factor y x) * _
  rw [div_mul_cancel,add_comm y x]
  exact (D.difference x y).choose_spec

theorem same_weight (L : Set M) {x y : M} (eq : Theta.weight D.factor L x =
    Theta.weight D.factor L y) (l : M) (hl : l ∈ L) :
    Commute (D.lift l) (D.lift x * (D.lift y)⁻¹) := by
  have h : D.factor l x / D.factor x l = D.factor l y / D.factor y l := by
    apply Units.ext
    simpa [Theta.weight,div_eq_mul_inv,Units.val_inv_eq_inv_val] using
      congrFun eq ⟨l,hl⟩
  unfold Commute SemiconjBy
  apply mul_right_cancel (b := D.lift y)
  rw [mul_assoc,mul_assoc,mul_assoc,inv_mul_cancel,mul_one,D.exchange l x,h,D.exchange l y]
  rw [← mul_assoc _ (D.E.scalar _) (D.lift y * D.lift l),(D.E.central _ _).symm.eq,mul_assoc,← mul_assoc _ (D.lift y),inv_mul_cancel_right]

theorem separate {L R : Set M} (nd : D.PerfectPairing) (iso : D.Isotropic R)
    (sum : ∀ x : M, ∃ l ∈ L, ∃ r ∈ R, x = l+r)
    {x y : M} (hx : x ∈ R) (hy : y ∈ R)
    (eq : Theta.weight D.factor L x = Theta.weight D.factor L y) : x = y := by
  have h : D.E.q (D.lift x * (D.lift y)⁻¹) = 1 := by
    apply nd
    intro t
    obtain ⟨l,hl,r,hr,e⟩ := sum (D.E.q t).toAdd
    have proj : D.E.q t = D.E.q (D.lift l * D.lift r) := by
      rw [map_mul,D.over,D.over]
      exact congrArg Multiplicative.ofAdd e
    obtain ⟨a,rfl⟩ := D.E.compare proj
    exact (D.E.central a _).symm.mul_right
      ((D.same_weight L eq l hl).symm.mul_right
        ((iso x hx r hr).mul_left (iso y hy r hr).inv_left))
  rw [map_mul,map_inv,D.over,D.over,mul_inv_eq_one] at h
  exact Multiplicative.ofAdd.injective h

end OddTheta
end
end ACSP.Arithmetic.Dihedral
