import ACSP.WildTraces

/-! # Detecting scalar wild inertia from traces

The identity tr(A)^2 = 2 tr(A^2) says that the two roots coincide.
Finite order in characteristic zero rules out a nontrivial Jordan block.
-/
namespace ACSP.Hecke.Wild
open Matrix
noncomputable section
variable {G K R : Type} [Group G] [Field K] [CommRing R]

def ScalarTrace (τ : G → K) : Prop := ∀ g, (τ g)^2 = 2 * τ (g^2)

theorem scalarTrace_of_twist (i : R →+* K) (ρ : G →* GL (Fin 2) R)
    (n : ℕ) (kill : ∀ g, GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (ρ g) ^ n) *
      ρ g = 1) : ScalarTrace (fun g => i (ρ g).val.trace) := by
  intro g
  let d := GeneralLinearGroup.det (ρ g) ^ n
  have e : ρ g = (GeneralLinearGroup.scalar (Fin 2) d)⁻¹ := by
    rw [← inv_mul_cancel_left (GeneralLinearGroup.scalar (Fin 2) d) (ρ g),kill g,mul_one]
  rw [← map_inv] at e
  have h := congrArg Units.val e
  rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal] at h
  simp only [_root_.map_pow,Units.val_pow_eq_pow_val,h,smul_pow,one_pow,trace_smul,
    trace_one,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul,map_mul,map_ofNat]
  ring

theorem scalar_of_trace [CharZero K] (ρ : G →* GL (Fin 2) K) (fin : Finite ρ.range)
    (tr : ScalarTrace (fun g => (ρ g).val.trace)) (g : G) :
    ∃ a : K, (ρ g).val = a • (1 : Matrix (Fin 2) (Fin 2) K) := by
  let A := (ρ g).val
  let a := A.trace / 2
  have ht : A.trace ^ 2 = 2 * (A ^ 2).trace := by
    simpa only [_root_.map_pow,Units.val_pow_eq_pow_val] using tr g
  have hd : a ^ 2 = A.det := by
    unfold a
    linear_combination -(1/2:K) * twice_det A - (1/4:K) * ht
  have nz : a ≠ 0 := by
    intro z
    have u : IsUnit A.det := (GeneralLinearGroup.det (ρ g)).isUnit
    exact u.ne_zero (by rw [← hd,z,zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨m,pos,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (ρ.rangeRestrict g))
  have tors : A ^ m = 1 := by
    have e : ρ g ^ m = 1 := congrArg Subtype.val eq
    unfold A
    rw [← Units.val_pow_eq_pow_val,e,Units.val_one]
  have norm : a⁻¹ • A = 1 := by
    refine finite_unipotent _ ?_ ?_ (Nat.mul_pos (by decide : 0 < 2) pos) ?_
    · rw [trace_smul,smul_eq_mul,inv_mul_eq_iff_eq_mul₀ nz]
      unfold a
      ring
    · rw [det_smul,Fintype.card_fin,inv_pow,hd,inv_mul_cancel₀ (by rw [← hd]; exact pow_ne_zero _ nz)]
    rw [smul_pow,inv_pow,pow_mul,hd,← det_pow,tors,det_one,inv_one,one_smul,
      Nat.mul_comm,pow_mul,tors,one_pow]
  exact ⟨a,by rw [← norm,smul_inv_smul₀ nz]⟩

end
end ACSP.Hecke.Wild
