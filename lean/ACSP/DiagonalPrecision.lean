import ACSP.InducingParameters

/-!
# Diagonalizing a regular parameter to the required precision

If the residual diagonal entries are distinct, solve
X + [E,D] = diag(X) entry by entry. Conjugation by 1 + bE
then removes the off-diagonal error modulo b². Only finitely
many steps are used, over the ring of integers itself.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix

variable {A F I : Type*} [CommRing A] [Field F] [Fintype I] [DecidableEq I]
    (r : A →+* F) (units : ∀ a, r a ≠ 0 → IsUnit a) {d : I → A}

include units in
theorem correction (regular : Function.Injective (r ∘ d)) (X : Matrix I I A) :
    ∃ E : Matrix I I A, X + E * diagonal d = diagonal X.diag + diagonal d * E := by
  have solve (i j) : ∃ e : A, X i j + e * d j = diagonal X.diag i j + d i * e := by
    by_cases h : i = j
    · subst j
      exact ⟨0,by simp⟩
    have nz : r (d i - d j) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr (regular.ne h)
    obtain ⟨w,hw⟩ := (units _ nz).exists_right_inv
    refine ⟨w * X i j,?_⟩
    rw [diagonal_apply_ne _ h,zero_add]
    linear_combination -X i j * hw
  choose e he using solve
  refine ⟨of e,?_⟩
  ext i j
  rw [Matrix.add_apply,Matrix.add_apply,mul_diagonal,diagonal_mul]
  exact he i j

theorem error_identity (b : A) (D X E Z : Matrix I I A)
    (eq : X + E * D = Z + D * E) :
    (1 + b • E) * (D + b • X) = (D + b • Z) * (1 + b • E) +
      (b*b) • (E*X - Z*E) := by
  have ab : b • (E*D) = b • Z + b • (D*E) - b • X := by
    rw [← smul_add,← eq,smul_add,add_comm,add_sub_cancel_right]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,ab,smul_sub,mul_smul,smul_add]
  abel

theorem reduces_to_one {b : A} (z : r b = 0) (E : Matrix I I A) :
    r.mapMatrix (1 + b • E) = 1 := by
  have h : r.mapMatrix (b • E) = 0 := by
    ext i j
    change r (b * E i j) = 0
    rw [map_mul,z,zero_mul]
  rw [map_add,map_one,h,add_zero]

include units in
theorem improve {t : A} (zero : r t = 0) (n : ℕ)
    (regular : Function.Injective (r ∘ d)) (X : Matrix I I A) :
    ∃ (C : GL I A) (e : I → A) (Y : Matrix I I A),
      r.mapMatrix C.val = 1 ∧ r ∘ e = r ∘ d ∧
      C.val * (diagonal d + t^(n+1) • X) * C.inv = diagonal e + t^(n+2) • Y := by
  obtain ⟨E,hE⟩ := correction r units regular X
  let b := t^(n+1)
  have z : r b = 0 := by unfold b; rw [map_pow,zero,zero_pow (Nat.succ_ne_zero n)]
  have red := reduces_to_one r z E
  have inv : IsUnit (1 + b • E) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply units
    rw [RingHom.map_det,red,det_one]
    exact one_ne_zero
  obtain ⟨C,hC⟩ := inv
  let e := d + b • X.diag
  let Z := E*X - diagonal X.diag*E
  refine ⟨C,e,t^n • (Z * C.inv),by rw [hC]; exact red,?_,?_⟩
  · funext i
    simp [e,z]
  have diag : diagonal e = diagonal d + b • diagonal X.diag := by
    unfold e
    rw [← diagonal_smul,diagonal_add]
    rfl
  have eq : C.val * (diagonal d + b • X) =
      diagonal e * C.val + (b*b) • Z := by
    rw [hC,diag]
    exact error_identity b _ _ _ _ hE
  change C.val * (diagonal d + b • X) * C.inv = _
  have pow : b*b = t^(n+2) * t^n := by
    unfold b
    rw [← pow_add,← pow_add,show n+1+(n+1) = n+2+n by omega]
  rw [eq,Matrix.add_mul,Matrix.mul_assoc,C.val_inv,Matrix.mul_one,Matrix.smul_mul,pow,mul_smul]

include units in
theorem diagonal_precision {t : A} (zero : r t = 0)
    (kernel : ∀ a, r a = 0 → t ∣ a)
    (M : Matrix I I A) (red : r.mapMatrix M = diagonal (r ∘ d))
    (regular : Function.Injective (r ∘ d)) (n : ℕ) :
    ∃ (C : GL I A) (e : I → A) (X : Matrix I I A),
      r.mapMatrix C.val = 1 ∧ r ∘ e = r ∘ d ∧
      C.val * M * C.inv = diagonal e + t^(n+1) • X := by
  induction n with
  | zero =>
    have div (i j) : t ∣ (M - diagonal d) i j := by
      apply kernel
      have h := congrArg (fun B : Matrix I I F => B i j) red
      change r (M i j) = diagonal (r ∘ d) i j at h
      rw [Matrix.sub_apply,map_sub,h]
      by_cases e : i = j <;> simp [e]
    choose X eq using div
    have h : M - diagonal d = t • of X := by ext i j; exact eq i j
    exact ⟨1,d,of X,by simp,rfl,by
      change 1 * M * 1 = _
      rw [Matrix.one_mul,Matrix.mul_one,pow_one,← h,add_sub_cancel]⟩
  | succ n ih =>
    obtain ⟨C,e,X,hC,he,eq⟩ := ih
    obtain ⟨B,f,Y,hB,hf,res⟩ := improve r units zero n
      (d := e) (by rw [he]; exact regular) X
    refine ⟨B*C,f,Y,?_,hf.trans he,?_⟩
    · rw [Units.val_mul,map_mul,hB,hC,mul_one]
    · change B.val * C.val * M * (C.inv * B.inv) = _
      rw [Matrix.mul_assoc B.val,← Matrix.mul_assoc _ C.inv,Matrix.mul_assoc B.val,eq]
      exact res

end ACSP.Picard
