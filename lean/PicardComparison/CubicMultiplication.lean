import ACSP.AmpleCubicData
import ACSP.FiniteFromKernelCoordinates
import ACSP.SingleFibreFinite
import ACSP.CurveQuaternion
import ACSP.InvertibleMultiplication

/-! # Multiplication on y² + y = x³

The kernel of [2] has a single geometric point. A shift i with
i² = −1 makes the degree of [2] a square, since (1+i)² = [2]i.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

include u in
theorem odd_cubic (n : ℕ) (h : Odd n) : degree ((𝟙 X)^n).left = n^2 := by
  have := PrimeProduct.commutes X 2
  have := power_hom (X := X) n
  exact odd_degree u n h ((nonzero_iff rfl _).mpr (PrimeProduct.finite_power X (by
    rw [Ne,CharP.cast_eq_zero_iff k 2]
    exact h.not_two_dvd_nat)))

include u in
theorem two_finite : IsFinite ((𝟙 X)^2).left := by
  have := PrimeProduct.commutes X 2
  have := power_hom (X := X) 2
  let f := (𝟙 X)^2
  let K := equalizer f (1 : X ⟶ X)
  let j : K ⟶ X := equalizer.ι f 1
  have : IsProper K.hom := by
    rw [← Over.w j]
    exact inferInstanceAs (IsProper ((equalizer.ι f (1 : X ⟶ X)).left ≫ X.hom))
  let b : pt ⟶ K := equalizer.lift 1 (by rw [one_comp,comp_one])
  have uniq (x : pt ⟶ K) : x = b := by
    apply (cancel_mono j).mp
    have e : (x ≫ j)^2 = 1 := by
      have t : j ≫ f = j ≫ 1 := equalizer.condition _ _
      rw [comp_one] at t
      rw [← Category.comp_id (x ≫ j),← comp_pow,Category.assoc,t,comp_one]
    obtain ⟨a,ha⟩ := u.surjective (x ≫ j)
    rw [← ha,pow_two,← map_mul,← map_one u] at e
    have z : a.toAdd = 0 := HamiltonCurve.two _ (congrArg Multiplicative.toAdd (u.injective e))
    have za : a = 1 := congrArg Multiplicative.ofAdd z
    rw [← ha,za,map_one]
    exact (equalizer.lift_ι _ _).symm
  exact (KernelCoordinates.of_finite f (OriginDivisor.single_point b uniq).2).finite_map

include u in
theorem two_square (s : Shift k) (i : X ⟶ X)
    (act : ∀ x, u (.ofAdd x) ≫ i = u (.ofAdd (s.endomorphism x))) :
    ∃ d : ℕ, degree ((𝟙 X)^2).left = d^2 := by
  have := PrimeProduct.commutes X 2
  have := power_hom (X := X) 2
  have hi : IsMonHom i := hom_of_origin i (by simpa using act 0)
  have sq : i ≫ i = (𝟙 X)⁻¹ := by
    apply proper_ext
    intro x
    obtain ⟨a,rfl⟩ := u.surjective x
    change u (.ofAdd a.toAdd) ≫ i ≫ i = _
    have e : s.endomorphism (s.endomorphism a.toAdd) = -a.toAdd :=
      DFunLike.congr_fun s.square a.toAdd
    rw [← Category.assoc,act,act,e,ofAdd_neg,map_inv,GrpObj.comp_inv,Category.comp_id]
    rfl
  have di : degree i.left = 1 := by
    have w := FiniteDegree.multiply rfl rfl i i
    rw [sq,CurveDegree.inverse_degree] at w
    exact Nat.eq_one_of_mul_eq_one_left w.symm
  let t := 𝟙 X * i
  have ht : IsMonHom t := hom_of_origin t (by unfold t; rw [comp_mul,one_comp,one_comp,_root_.mul_one])
  have tt : t ≫ t = ((𝟙 X)^2) ≫ i := by
    unfold t
    rw [mul_comp,Category.id_comp,comp_mul,Category.comp_id,sq,pow_two,mul_comp,Category.id_comp]
    rw [_root_.mul_comm i (𝟙 X)⁻¹,_root_.mul_mul_mul_comm,mul_inv_cancel,_root_.one_mul]
  refine ⟨degree t.left,?_⟩
  have w := FiniteDegree.multiply rfl rfl t t
  rw [tt,FiniteDegree.multiply rfl rfl _ i,di,_root_.mul_one] at w
  exact w.trans (pow_two _).symm

end
end ACSP.Polarization.Snapper
