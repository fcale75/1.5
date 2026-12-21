import ACSP.SemistablePeriods

/-! # Maps to Tate twists from the period comparison -/
namespace ACSP.TwoLines.Period
open Matrix OddDivision FiniteIdeles
open scoped Matrix
noncomputable section
local notation "L" => PadicAlgCl 2
variable {K I J : Type} [Field K] {π : Galois K →* GL (Fin 2) (PadicAlgCl 2)}
    {D : Filtered (PadicAlgCl 2) I J}

open scoped Classical
attribute [local instance] Matrices.ring Matrices.alg Matrices.nontrivial
namespace Matrices
variable (P : Matrices π D)

def image (n : ℕ) (A : Two L) : I → Two L :=
  if h : TateMap π n A then (P.from_galois h).choose else 0

theorem image_eq {n : ℕ} {A : Two L} (h : TateMap π n A) (i : I) :
    extend (P.C i) (P.image n A i) = P.backward n A i := by
  rw [image,dite_eq_left h]
  exact (P.from_galois h).choose_spec i

theorem lift [Nonempty I] (n : ℕ) (T : I → Two L) (h : D.Morphism n T) :
    ∃ A, TateMap π n A ∧ P.image n A = T := by
  obtain ⟨A,hA⟩ := P.from_filtered h
  have e (i) : P.backward n A i = extend (P.C i) (T i) :=
    transport_inverse _ _ (hA i).symm
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have a : TateMap π n A := by
    apply (P.fixed_iff i n A).mp
    intro g
    rw [e,send_extend]
  exact ⟨A,a,funext fun j => extend_inj ((P.image_eq a j).trans (e j))⟩

theorem image_zero (n : ℕ) : P.image n 0 = 0 := by
  have h : TateMap π n 0 := by intro g; rw [zero_mul,mul_zero,smul_zero]
  funext i
  apply extend_inj (C := P.C i)
  rw [P.image_eq h,backward,transport,Pi.zero_apply,map_zero,mul_zero,zero_mul,smul_zero]

theorem faithful [Nonempty I] (n : ℕ) (A : Two L) (h : TateMap π n A)
    (e : P.image n A = 0) : A = 0 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  apply transport_inj (P.p i)⁻¹ (P.t i)⁻¹ n
  change P.backward n A i = _
  rw [← P.image_eq h,e,Pi.zero_apply,transport,map_zero,mul_zero,zero_mul,smul_zero]

theorem image_mul (n m : ℕ) (A B : Two L) (a : TateMap π n A) (b : TateMap π m B) :
    P.image (n+m) (A*B) = P.image n A * P.image m B := by
  have c : TateMap π (n+m) (A*B) := by
    intro g
    rw [Matrix.mul_assoc,b,Matrix.mul_smul,← Matrix.mul_assoc,a,Matrix.smul_mul,
      Matrix.mul_assoc,smul_smul,pow_add,mul_comm (((cyclo₂ K g)⁻¹).val^m)]
  funext i
  apply extend_inj (C := P.C i)
  rw [P.image_eq c,Pi.mul_apply,map_mul,P.image_eq a,P.image_eq b]
  exact transport_mul _ _ n m A B

def comparison [Nonempty I] : TateComparison π D where
  image := P.image
  full := P.lift
  zero := P.image_zero
  faithful := P.faithful
  comp := P.image_mul

include P in
theorem monodromy [Finite I] (nz : D.N ≠ 0) : NonzeroMonodromy π := by
  have : Nonempty I := by
    by_contra h
    exact nz (funext fun i => (h ⟨i⟩).elim)
  exact ⟨I,J,inferInstance,D,nz,⟨P.comparison⟩⟩

end Matrices
end
end ACSP.TwoLines.Period
