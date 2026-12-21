import ACSP.ScalarSystem
import ACSP.OddRoot

/-!
# A determinant twist at the odd division place

For a scalar action on wild inertia, choose an open normal subgroup on
which the top left entry is one modulo two. Its order as a root of unity
is odd, so the entry is already one. If the subgroup has index 2n+1,
the twist by the nth power of the determinant is trivial on wild inertia.
-/
namespace ACSP.Hecke.GaloisFamily
open Matrix OddDivision
noncomputable section

variable {K I Q k : Type} [NormedField K] [IsUltrametricDist K]
    (P : GaloisFamily K I Q)

def determinantTwist (i : I) (n : ℕ) : P.Γ →* GL (Fin 2) (order K) where
  toFun g := GeneralLinearGroup.scalar _ ((GeneralLinearGroup.det (P.ρ i g)) ^ n) * P.ρ i g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul,map_mul,mul_pow,map_mul]
    have comm (a : (order K)ˣ) : Commute (GeneralLinearGroup.scalar (Fin 2) a) (P.ρ i g) := by
      apply Units.ext
      simp only [Units.val_mul,GeneralLinearGroup.coe_scalar]
      exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq
    rw [mul_assoc,← mul_assoc _ (P.ρ i g), (comm _).eq, mul_assoc, mul_assoc]

theorem determinantTwist_val (i : I) (n : ℕ) (g : P.Γ) :
    (P.determinantTwist i n g).val = (P.ρ i g).val.det ^ n • (P.ρ i g).val := by
  change (GeneralLinearGroup.scalar _ ((GeneralLinearGroup.det (P.ρ i g)) ^ n) * P.ρ i g).val = _
  rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Units.val_pow_eq_pow_val,
    GeneralLinearGroup.val_det_apply,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,
    Matrix.smul_mul,one_mul]

variable [CharZero K] [Field k] [CharP k 2] (σ : order K →+* k)

include σ in
theorem scalar_exponent {i : I} (sc : P.Scalar i) :
    ∃ m : ℕ, Odd m ∧ ∀ w : P.wild, P.inertia i w ^ m = 1 := by
  let f := fun w : P.wild => (P.inertia i w).val 0 0 - 1
  have ct : Continuous f := ((P.cont i 0 0).comp continuous_subtype_val).sub continuous_const
  have op := (open_multiples (two_ne_zero : (2:order K) ≠ 0)).preimage ct
  have one : (1 : P.wild) ∈ f ⁻¹' {x : order K | (2:order K) ∣ x} := by
    change (2:order K) ∣ (P.inertia i 1).val 0 0 - 1
    rw [map_one,Units.val_one,one_apply_eq,sub_self]
    exact dvd_zero _
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  refine ⟨M.index,P.odd N,fun w => ?_⟩
  rw [← map_pow]
  let u := w^M.index
  obtain ⟨d,hd⟩ := sc u
  have small : (2:order K) ∣ (P.inertia i u).val 0 0 - 1 := sub (M.pow_index_mem w)
  rw [hd,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one] at small
  obtain ⟨z,hz⟩ := small
  have red : σ d = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one σ,← map_sub,hz,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]
  obtain ⟨r,odd,hr⟩ := P.order_odd i u
  have pow : d^r = 1 := by
    have val := congrArg (fun x : GL (Fin 2) (order K) => x.val 0 0) hr
    simpa only [Units.val_pow_eq_pow_val,hd,smul_pow,one_pow,Matrix.smul_apply,
      one_apply_eq,smul_eq_mul,mul_one,Units.val_one] using val
  have nz : (r:k) ≠ 0 := by
    obtain ⟨s,rfl⟩ := odd
    simp [CharTwo.two_eq_zero]
  apply Units.ext
  rw [hd,Balls.odd_root σ nz pow red,one_smul,Units.val_one]

include σ in
theorem trivial_twist {i : I} (sc : P.Scalar i) :
    ∃ n : ℕ, P.wild ≤ (P.determinantTwist i n).ker := by
  obtain ⟨_,⟨n,rfl⟩,pow⟩ := P.scalar_exponent σ sc
  refine ⟨n,fun g hg => ?_⟩
  let w : P.wild := ⟨g,hg⟩
  obtain ⟨d,hd⟩ := sc w
  apply Units.ext
  rw [P.determinantTwist_val]
  change (P.inertia i w).val.det ^ n • (P.inertia i w).val = _
  rw [hd,Matrix.det_smul,Fintype.card_fin,det_one,mul_one,smul_smul,← pow_mul,← pow_succ]
  have val := congrArg Units.val (pow w)
  simpa only [Units.val_pow_eq_pow_val,hd,smul_pow,one_pow] using val

end
end ACSP.Hecke.GaloisFamily
