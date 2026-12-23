import ACSP.CurvePolarPowers
import ACSP.CurveZeroDegree
import ACSP.CurveEulerIndex

/-! # The degree of multiplication on an elliptic curve

Apply the index theorem to the inverse of a principal line bundle.
The root at 1 is simple. Riemann–Roch and the tower formula then give
the degree of every multiplication map, including inseparable maps.
-/
namespace ACSP.CurveDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical TensorProduct
variable {k : Type} [Field k] [IsAlgClosed k]
set_option maxHeartbeats 2400000
open MonObj Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Index
open Arithmetic.Dihedral Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {A : Type} [AddCommGroup A] (P : PicardSystem E.left A) (S : PicardProducts E)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable [GeometricallyIntegral E.hom] (a : A)
  (sep : Function.Injective (fun x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E => changeAt P x a))
  {L : LinePredicates k} (R : PrincipalRR P a L.invariants.degree (L.invariants.dim E))

include S sep in
theorem natural_degree (U : AbelianIndexLaw L.invariants E)
    (pr : L.principal (X := E) (P.rep a)) (hd : numericalDimension E = 1) (n : ℕ) :
    degree ((𝟙 E)^n : E ⟶ E).left = n^2 := by
  obtain ⟨q,eq⟩ := U.polynomial P a (U.principal_ample _ pr) (-a)
  obtain ⟨V⟩ := U.rr P a pr
  have h0 : q.eval 0 ≠ 0 := by
    have d := V.rr (-a)
    rw [polar_negative P S a sep V] at d
    change _ = (degree ((𝟙 E)⁻¹ : E ⟶ E).left : ℤ) at d
    rw [inverse_degree,Nat.cast_one] at d
    have e := eq 0
    rw [Nat.cast_zero,zero_smul,zero_add] at e
    rw [e,Ne,Int.cast_eq_zero]
    intro h
    rw [h] at d
    norm_num at d
  have rel (m : ℕ) : q.eval ((m:ℝ)+1)^2 = (degree ((𝟙 E)^m : E ⟶ E).left : ℝ) := by
    have e := eq (m+1)
    rw [Nat.cast_add,Nat.cast_one,add_nsmul,one_smul,add_neg_cancel_right] at e
    have d := V.rr (m • a)
    rw [polar_power P S a sep V m] at d
    rw [e]
    exact_mod_cast d
  have h1 : q.eval 1 = 0 := by
    have h := rel 0
    rw [Nat.cast_zero,zero_add,pow_zero,zero_degree hd,Nat.cast_zero] at h
    exact sq_eq_zero_iff.mp h
  apply dilation_degree q h0 h1 (index_bound P hd U a pr q eq h0)
  intro m
  rw [← Nat.cast_mul,rel,rel,← Nat.cast_mul]
  have := power_hom (X := E) n
  have := power_hom (X := E) m
  have d := multiply (X := E) (Y := E) (Z := E) rfl rfl ((𝟙 E)^n) ((𝟙 E)^m)
  rw [comp_pow,Category.comp_id,← pow_mul] at d
  exact congrArg (Nat.cast : ℕ → ℝ) d

include S sep in
theorem integer_degree (U : AbelianIndexLaw L.invariants E)
    (pr : L.principal (X := E) (P.rep a)) (hd : numericalDimension E = 1) (n : ℤ) :
    (degree ((𝟙 E)^n : E ⟶ E).left : ℤ) = n^2 := by
  have nat := natural_degree P S a sep U pr hd
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,nat,Nat.cast_pow]
  | negSucc m =>
    have := power_hom (X := E) (m+1)
    have : IsMonHom ((𝟙 E)⁻¹) := by rw [CategoryTheory.Hom.inv_def]; infer_instance
    have d := multiply (X := E) (Y := E) (Z := E) rfl rfl ((𝟙 E)^(m+1)) ((𝟙 E)⁻¹)
    rw [GrpObj.comp_inv,Category.comp_id,nat,inverse_degree,_root_.mul_one] at d
    rw [zpow_negSucc,d,Int.negSucc_eq,neg_sq,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

end
end ACSP.CurveDegree
