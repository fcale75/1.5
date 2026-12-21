import ACSP.SimPadic

/-!
# Finite order at the level used on the surface

At depth at least two the principal group over the t-adic integers
is torsion free, even for t = 2. The argument works for scalars and
matrices. In the expansion of a power minus one keep the right factor X.
For exponent t, removing one extra factor of t leaves a unit times X.
-/
namespace ACSP.Picard.Sim
open Matrix Shear
noncomputable section
variable {t : ℕ} [Fact t.Prime]

section
variable {R : Type} [Ring R] [Algebra (PadicInt.subring t) R]

theorem power_factor (b : (PadicInt.subring t)) (X : R) (n : ℕ) :
    ∃ Y : R, (1 + b • X)^n = 1 + b • (((n:(PadicInt.subring t)) • (1:R) + b • Y) * X) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Y,e⟩ := ih
    refine ⟨Y + ((n:(PadicInt.subring t)) • (1:R) + b • Y) * X,?_⟩
    rw [pow_succ,e,mul_add,mul_one,mul_smul_comm,Nat.cast_succ]
    simp only [smul_add,add_smul,one_smul,add_mul,smul_mul_assoc,one_mul]
    abel

variable [Module.IsTorsionFree (PadicInt.subring t) R]
    (unit : ∀ Y : R, IsUnit (1 + (t:(PadicInt.subring t)) • Y))

include unit in
theorem finite_order_deep {n : ℕ} (pos : 0 < n) (X : R)
    (finite : (1 + (t:(PadicInt.subring t))^2 • X)^n = 1) : X = 0 := by
  have nz : (t:(PadicInt.subring t)) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : t.Prime).ne_zero
  have reduce (m : ℕ) (Z : R) (h : (1 + (t:(PadicInt.subring t))^2 • Z)^m = 1) :
      ∃ Y : R, ((m:(PadicInt.subring t)) • (1:R) + (t:(PadicInt.subring t))^2 • Y) * Z = 0 := by
    obtain ⟨Y,e⟩ := power_factor ((t:(PadicInt.subring t))^2) Z m
    rw [e,add_eq_left,smul_eq_zero] at h
    exact ⟨Y,h.resolve_left (pow_ne_zero _ nz)⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : t ∣ n
    · obtain ⟨m,rfl⟩ := hn
      have mp := Nat.pos_of_mul_pos_left pos
      have lt : m < t*m := by
        simpa using Nat.mul_lt_mul_of_pos_right (Fact.out : t.Prime).one_lt mp
      apply ih m lt mp
      obtain ⟨Y,e⟩ := power_factor ((t:(PadicInt.subring t))^2) X m
      rw [Nat.mul_comm,pow_mul,e] at finite
      obtain ⟨Z,hZ⟩ := reduce _ _ finite
      rw [pow_two,mul_smul,← smul_add,smul_mul_assoc,smul_eq_zero,
        (unit Z).mul_right_eq_zero] at hZ
      rw [e,pow_two,hZ.resolve_left nz,smul_zero,add_zero]
    obtain ⟨Y,hY⟩ := reduce _ _ finite
    have u : IsUnit (n:(PadicInt.subring t)) := residue_unit _ (by
      change PadicInt.toZMod (p := t) (n:ℤ_[t]) ≠ 0
      rw [map_natCast]; exact fun e => hn ((ZMod.natCast_eq_zero_iff n t).mp e))
    obtain ⟨a,ha⟩ := u.exists_right_inv
    have eq : (n:(PadicInt.subring t)) • (1:R) + (t:(PadicInt.subring t))^2 • Y =
        (n:(PadicInt.subring t)) • (1 + (t:(PadicInt.subring t)) • (a • (t:(PadicInt.subring t)) • Y)) := by
      rw [smul_add,smul_comm (t:(PadicInt.subring t)) a,← mul_smul,ha,one_smul,pow_two,mul_smul]
    rw [eq,smul_mul_assoc,smul_eq_zero] at hY
    exact (unit _).mul_right_eq_zero.mp (hY.resolve_left u.ne_zero)

end

theorem torsion_scalar {z : (PadicInt.subring t)} (near : ∃ x : (PadicInt.subring t), z = 1 + (t:(PadicInt.subring t))^2 * x)
    {n : ℕ} (pos : 0 < n) (fin : z^n = 1) : z = 1 := by
  obtain ⟨x,rfl⟩ := near
  have unit (y : (PadicInt.subring t)) : IsUnit (1 + (t:(PadicInt.subring t)) • y) := by
    apply residue_unit
    rw [smul_eq_mul]
    let r : PadicInt.subring t →+* ZMod t := PadicInt.toZMod
    change r ((1 : PadicInt.subring t) + (t:PadicInt.subring t) * y) ≠ 0
    rw [map_add,map_one,map_mul,map_natCast,ZMod.natCast_self,zero_mul,add_zero]
    exact one_ne_zero
  have := finite_order_deep unit pos x fin
  rw [this,mul_zero,add_zero]

variable {q : ℕ}
local notation "O" => PadicInt.subring t

theorem torsion_entry (X : Mat O) {n : ℕ} (pos : 0 < n)
    (fin : (entry ((t:O)^(q+2)) X)^n = 1) : entry ((t:O)^(q+2)) X = 1 := by
  have inj : Function.Injective ((O).subtype.mapMatrix : Mat O → Mat ℚ_[t]) := by
    intro x y e
    exact Matrix.ext fun i j => Subtype.ext (congrArg (fun g => g i j) e)
  unfold entry at *
  rw [← map_pow,← map_one (O).subtype.mapMatrix,inj.eq_iff] at fin
  rw [pow_add,mul_comm,mul_smul] at fin
  have un (Y : Mat O) : IsUnit (1 + (t:O) • Y) := by
    simpa only [Nat.zero_add,pow_one] using invertible t 0 Y
  have zero := finite_order_deep (t := t) (R := Mat O) un pos ((t:O)^q • X) fin
  rw [pow_add,mul_comm,mul_smul,zero,smul_zero,add_zero,map_one]

theorem torsion_det (X : Mat O) {n : ℕ} (pos : 0 < n)
    (fin : (entry ((t:O)^(q+2)) X).det^n = 1) : (entry ((t:O)^(q+2)) X).det = 1 := by
  unfold entry at *
  rw [← RingHom.map_det,← map_pow,← map_one (O).subtype,(O).subtype_injective.eq_iff] at fin
  rw [← RingHom.map_det,← map_one (O).subtype,(O).subtype_injective.eq_iff]
  apply torsion_scalar _ pos fin
  rw [det_one_add_smul]
  generalize Polynomial.eval ((t:O)^(q+2)) _ = c
  refine ⟨X.trace * (t:O)^q + c * ((t:O)^q)^2 * (t:O)^2,?_⟩
  rw [pow_add]
  generalize (t:O)^q = u
  generalize (t:O)^2 = v
  ring

variable {I : Type}

theorem principal_torsion {g : GroupAt ℚ_[t] I} (deep : g ∈ P t I (2*q+1))
    {n : ℕ} (pos : 0 < n) (fin : g^n = 1) : g = 1 := by
  refine Prod.ext deep.1 (funext fun i => Units.ext ?_)
  obtain ⟨X,h⟩ := deep.2 i
  have f : (blockMap i g)^n = 1 := by rw [← map_pow,fin,map_one]
  change (g.2 i).val ^ n = 1 at f
  rw [h] at f ⊢
  exact torsion_entry X pos f

theorem principal_det {g : GroupAt ℚ_[t] I} (deep : g ∈ P t I (2*q+1))
    (i : I) {n : ℕ} (pos : 0 < n) (fin : (g.2 i).val.det^n = 1) :
    (g.2 i).val.det = 1 := by
  obtain ⟨X,h⟩ := deep.2 i
  rw [h] at fin ⊢
  exact torsion_det X pos fin

end
end ACSP.Picard.Sim
