import ACSP.CurveQuaternion
import ACSP.HamiltonRestriction

/-! # A full integral matrix ring on the original product -/
namespace ACSP.Inversion.HamiltonCurve
open Hermitian.QuaternionModel.Hamilton Matrix
open scoped Classical Quaternion
noncomputable section
variable {k J : Type} [Field k] [CharP k 2] [Fintype J] [DecidableEq J]


def integerQuaternion : ℍ[ℤ] →+* Rational where
  toFun x := ⟨x.re,x.imI,x.imJ,x.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intros; ext <;> simp
  map_mul' := by intros; ext <;> simp [sub_eq_add_neg]

theorem integer_injective : Function.Injective integerQuaternion := by
  intro x y h
  ext
  · exact Int.cast_injective (α := ℚ) (congrArg QuaternionAlgebra.re h)
  · exact Int.cast_injective (α := ℚ) (congrArg QuaternionAlgebra.imI h)
  · exact Int.cast_injective (α := ℚ) (congrArg QuaternionAlgebra.imJ h)
  · exact Int.cast_injective (α := ℚ) (congrArg QuaternionAlgebra.imK h)

def integerMatrix (J : Type) [Fintype J] [DecidableEq J] :
    Matrix J J ℍ[ℤ] →+* Matrix J J Rational := integerQuaternion.mapMatrix

theorem matrix_injective : Function.Injective (integerMatrix J) := by
  intro x y h
  exact Matrix.ext fun i j => integer_injective (congrArg (fun m => m i j) h)

theorem integer_multiple (x : Rational) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ a, integerQuaternion a = n • x := by
  let f : Fin 4 → ℚ := ![x.re,x.imI,x.imJ,x.imK]
  let n := ∏ i, (f i).den
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (f i).den_ne_zero
  have ex (i : Fin 4) : ∃ a : ℤ, (a : ℚ) = n • f i := by
    obtain ⟨z,hz⟩ := (show (f i).den ∣ n from Finset.dvd_prod_of_mem _
      (Finset.mem_univ i))
    refine ⟨(z : ℤ) * (f i).num,?_⟩
    rw [nsmul_eq_mul,hz,Nat.cast_mul,mul_comm ((f i).den : ℚ),mul_assoc,
      Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]
  choose a ha using ex
  refine ⟨n,hn,⟨a 0,a 1,a 2,a 3⟩,?_⟩
  ext
  · exact ha 0
  · exact ha 1
  · exact ha 2
  · exact ha 3

theorem matrix_multiple (x : Matrix J J Rational) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ a, integerMatrix J a = n • x := by
  choose m nz a ha using fun i : J × J => integer_multiple (x i.1 i.2)
  let n := ∏ i, m i
  choose b hb using fun i => (show m i ∣ n from Finset.dvd_prod_of_mem m (Finset.mem_univ i))
  refine ⟨n,Finset.prod_ne_zero_iff.mpr fun i _ => nz i,Matrix.of fun i j => b (i,j) • a (i,j),?_⟩
  apply Matrix.ext
  intro i j
  change integerQuaternion (b (i,j) • a (i,j)) = n • x i j
  rw [map_nsmul,ha,hb (i,j),mul_comm,mul_smul]


def Omega.powerAction (w : Omega k) (J : Type) [Fintype J] [DecidableEq J] :
    Matrix J J ℍ[ℤ] →+* AddMonoid.End (J → Points k) where
  toFun M := {
    toFun := fun x i => ∑ j, w.integral (M i j) (x j)
    map_zero' := by ext; simp
    map_add' := by intro x y; funext i; simp [Finset.sum_add_distrib] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    funext i
    change ∑ j, w.integral ((0 : Matrix J J ℍ[ℤ]) i j) (x j) = 0
    simp
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    funext i
    change ∑ j, w.integral ((1 : Matrix J J ℍ[ℤ]) i j) (x j) = x i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      rw [one_apply_ne ne.symm,map_zero]
      rfl
    · simp
  map_add' := by
    intro M N
    apply AddMonoidHom.ext
    intro x
    funext i
    change ∑ j, w.integral ((M+N) i j) (x j) =
      (∑ j, w.integral (M i j) (x j)) + ∑ j, w.integral (N i j) (x j)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.add_apply,map_add]
    rfl
  map_mul' := by
    intro M N
    apply AddMonoidHom.ext
    intro x
    funext i
    change ∑ j, w.integral ((M*N) i j) (x j) =
      ∑ l, w.integral (M i l) (∑ j, w.integral (N l j) (x j))
    simp only [Matrix.mul_apply,map_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun l j => w.integral (M i l) (w.integral (N l j) (x j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ l, (w.integral (M i l * N l j) : AddMonoid.End (Points k))) (x j) = _
    let ev : AddMonoid.End (Points k) →+ Points k :=
      ⟨⟨fun u => u (x j),rfl⟩,fun _ _ => rfl⟩
    rw [show (∑ l, w.integral (M i l * N l j)) (x j) =
        ∑ l, w.integral (M i l * N l j) (x j) from
          map_sum ev (fun l => w.integral (M i l * N l j)) Finset.univ]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; rfl


end
end ACSP.Inversion.HamiltonCurve

