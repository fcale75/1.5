import ACSP.FiniteInvertedAction
import ACSP.FiniteIsometryPerfect
import ACSP.RationalQuotients

/-! # Every finite quotient of a local isometry group is trivial -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel Topology NumberField IsDedekindDomain OddDivision Sp Matrix
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]

theorem symplectic_finite_image {K A : Type} [Field K] [CharZero K] [Group A] [Finite A]
    (f : GroupSp I K →* A) (g : GroupSp I K) : f g = 1 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let x := basis K (Sum.inl i : I ⊕ I)
  have nx : x ≠ 0 := by
    intro eq
    simpa [x,Sp.basis] using congrFun eq (Sum.inl i)
  have kill (b : K) : f (trv x b) = 1 := by
    have pow (a : K) (n : ℕ) : trv x (n * a) = trv x a ^ n := by
      induction n with
      | zero =>
        simp only [Nat.cast_zero,zero_mul,pow_zero]
        apply eq_of_act
        intro y
        rw [trv_act,act_one,zero_mul,zero_smul,add_zero]
      | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,trv_add,ih,pow_succ]
    have nz : (Nat.card A : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have e := pow (b / Nat.card A) (Nat.card A)
    rw [mul_div_cancel₀ _ nz] at e
    rw [e,map_pow]
    exact pow_card_eq_one'
  exact MonoidHom.mem_ker.mp (show g ∈ f.ker by rw [kernel_full f nx kill]; trivial)

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (d : I → Fˣ) (norm : B.NormTheorem)

include norm in
theorem no_finite_images : NoFiniteImages (groups B d) := by
  intro v
  let K := v.adicCompletion F
  let σ := algebraMap F (v.adicCompletion F)
  let a := localDiagonal d σ
  let e := (factors B d).model v
  intro A _ _ f x
  obtain ⟨y,rfl⟩ := e.symm.surjective x
  by_cases dv : B.divisionAt v
  · let R : CompletedDivision B (v.adicCompletion F) := ⟨σ,dv⟩
    have iso : ∃ z, (R.model.hermitian a).h z z = 0 ∧ z ≠ 0 := by
      obtain ⟨i,j,ne⟩ := exists_pair_ne I
      obtain ⟨x,y,h,_⟩ := hyperbolic d v norm ne
      refine ⟨x,h.1,?_⟩
      intro eq
      have one := h.2.2.1
      change x = 0 at eq
      simp [eq,QuaternionModel.hermitian] at one
    exact R.model.trivial_finite_image a (Isotropic.normal R.model a iso)
      (f.comp e.symm.toMonoidHom) y
  obtain ⟨δ,adj⟩ := SplitReduction.splitting dv
  let g := ((B.localModel σ).standardRows a δ adj).equiv
  obtain ⟨z,rfl⟩ := g.surjective y
  exact symplectic_finite_image ((f.comp e.symm.toMonoidHom).comp g.toMonoidHom) z

end
end ACSP.Arithmetic.FiniteIsometries
