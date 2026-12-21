import ACSP.SemistableLattice

/-! # Matrices acting on comparison periods -/
namespace ACSP.TwoLines.Period
open Matrix OddDivision FiniteIdeles
open scoped Matrix
noncomputable section
variable {L C B : Type} [Field L] [CommRing C] [Algebra L C] [CommRing B] [Algebra L B]


def extend (C : Type) [CommRing C] [Algebra L C] : Two L →+* Two C :=
  (algebraMap L C).mapMatrix

theorem extend_apply (A : Two L) (i j : Fin 2) : extend C A i j = algebraMap L C (A i j) :=
  rfl

theorem extend_inj [Nontrivial C] : Function.Injective (extend (L := L) C) := by
  intro A B h
  ext i j
  exact (algebraMap L C).injective (congrArg (fun M => M i j) h)

theorem extend_smul (a : L) (A : Two L) :
    extend C (a • A) = (algebraMap L C a) • extend C A := by
  ext i j
  simp only [extend_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

def send (f : C →ₐ[L] B) : Two C →+* Two B := f.toRingHom.mapMatrix

theorem send_apply (f : C →ₐ[L] B) (M : Two C) (i j : Fin 2) :
    send f M i j = f (M i j) := rfl

theorem send_extend (f : C →ₐ[L] B) (A : Two L) :
    send f (extend C A) = extend B A := by
  ext i j
  rw [send_apply,extend_apply,extend_apply,AlgHom.commutes]

theorem send_smul (f : C →ₐ[L] B) (a : C) (M : Two C) :
    send f (a • M) = f a • send f M := by
  ext i j
  simp only [send_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

def integral (O : Subalgebra L C) (M : Two C) : Prop := ∀ i j, M i j ∈ O

theorem integral.mul {O : Subalgebra L C} {M N : Two C}
    (a : integral O M) (b : integral O N) : integral O (M*N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact O.sum_mem fun x _ => O.mul_mem (a i x) (b x j)

theorem integral.extend (O : Subalgebra L C) (M : Two L) : integral O (Period.extend C M) :=
  fun i j => O.algebraMap_mem (M i j)

def transport (p : GL (Fin 2) C) (t : Cˣ) (n : ℕ) (A : Two L) : Two C :=
  t.val ^ n • (p.inv * extend C A * p.val)

theorem transport_eq (p : GL (Fin 2) C) (t : Cˣ) (n : ℕ) (A : Two L) (M : Two C) :
    transport p t n A = M ↔ t.val ^ n • (extend C A * p.val) = p.val * M := by
  constructor
  · rintro rfl
    rw [transport,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,p.val_inv,
      one_mul]
  intro h
  rw [transport,Matrix.mul_assoc,← Matrix.mul_smul,h,← Matrix.mul_assoc,p.inv_val,one_mul]

end
end ACSP.TwoLines.Period
