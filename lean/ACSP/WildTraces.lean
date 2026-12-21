import ACSP.AbsoluteSpectrum

/-!
# Local compatibility on wild inertia only needs traces

The trace at g and its square determines the determinant. After
twisting, a matrix with the same characteristic polynomial as the
identity is unipotent. A unipotent of finite order in characteristic
zero is trivial.
-/
namespace ACSP.Hecke.Wild
open Matrix
noncomputable section
variable {K R : Type} [Field K] [CharZero K] [CommRing R]
local notation "Mat" => Matrix (Fin 2) (Fin 2)

theorem twice_det (A : Mat R) : 2*A.det = A.trace^2 - (A^2).trace := by
  simp only [det_fin_two,trace_fin_two,sq,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem finite_unipotent (A : Mat K) (tr : A.trace = 2) (det : A.det = 1)
    {m : ℕ} (pos : 0 < m) (tors : A^m = 1) : A = 1 := by
  have ch := A.aeval_self_charpoly
  rw [charpoly_fin_two,tr,det] at ch
  simp only [map_add,map_sub,map_mul,_root_.map_pow,Polynomial.aeval_X,
    map_one,map_ofNat] at ch
  have step : (A - 1) * A = A - 1 := by
    rw [← sub_eq_zero]
    convert ch using 1
    noncomm_ring
  have iter (n : ℕ) : A^n = 1 + (n:K) • (A-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih,add_mul,one_mul,Matrix.smul_mul,step,Nat.cast_succ,add_smul,one_smul]
      abel
  rw [iter,add_eq_left] at tors
  exact sub_eq_zero.mp ((smul_eq_zero.mp tors).resolve_left (Nat.cast_ne_zero.mpr pos.ne'))

theorem same_det (i : R →+* K) {A : Mat K} {B : Mat R}
    (tr : A.trace = i B.trace) (quad : (A^2).trace = i (B^2).trace) :
    A.det = i B.det := by
  apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
  rw [twice_det,tr,quad,← _root_.map_pow,← map_sub,← twice_det,map_mul,map_ofNat]

theorem twist_trivial {G : Type} [Group G] (i : R →+* K)
    (σ : G →* GL (Fin 2) K) (ρ : G →* GL (Fin 2) R)
    (fin : Finite σ.range) (tr : ∀ g, (σ g).val.trace = i (ρ g).val.trace)
    (n : ℕ) (kill : ∀ g, GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (ρ g) ^ n) *
      ρ g = 1) (g : G) :
    (σ g).val.det ^ n • (σ g).val = 1 := by
  have quad : ((σ g).val^2).trace = i ((ρ g).val^2).trace := by
    have t := tr (g^2)
    rw [_root_.map_pow,_root_.map_pow,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val] at t
    exact t
  have det := same_det i (tr g) quad
  have k := congrArg Units.val (kill g)
  rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Units.val_pow_eq_pow_val,
    GeneralLinearGroup.val_det_apply,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,
    Matrix.smul_mul,one_mul,Units.val_one] at k
  obtain ⟨m,pos,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (σ.rangeRestrict g))
  have tors : (σ g).val ^ m = 1 := by
    have e : σ g ^ m = 1 := congrArg Subtype.val eq
    rw [← Units.val_pow_eq_pow_val,e,Units.val_one]
  refine finite_unipotent _ ?_ ?_ pos ?_
  · have t := congrArg Matrix.trace k
    rw [trace_smul,smul_eq_mul,trace_one,Fintype.card_fin,Nat.cast_ofNat] at t
    rw [trace_smul,smul_eq_mul,det,tr,← _root_.map_pow,← map_mul,t,map_ofNat]
  · have d := congrArg Matrix.det k
    rw [det_smul,Fintype.card_fin,det_one] at d
    rw [det_smul,Fintype.card_fin,det,← _root_.map_pow,← _root_.map_pow,← map_mul,d,map_one]
  rw [smul_pow,tors,pow_right_comm,← det_pow,tors,det_one,one_pow,one_smul]

end
end ACSP.Hecke.Wild
