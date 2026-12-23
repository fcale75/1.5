import ACSP.DiagonalSignature
import ACSP.HurwitzRightScale

/-! # The multiplier of a rational similitude is totally positive

In a positive two-plane choose a vector whose image has vanishing
first coordinate. Both lengths are positive at every real place.
-/
namespace ACSP.Hermitian.QuaternionModel
noncomputable section
variable {F D I : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] {B : QuaternionModel F D} {d : I → Fˣ}

omit [Fintype I] [StarRing D] in
theorem common_positive_vector (i j l : I) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (T : (I → D) ≃ₗ[D] (I → D)) :
    ∃ x, x ≠ 0 ∧ x i = 0 ∧ T x i = 0 := by
  classical
  let e : I → I → D := fun r : I => Pi.single r (1:D)
  by_cases h : T (e j) i = 0
  · exact ⟨e j,by intro z; have eq := congrFun z j; simp [e] at eq,by simp [e,ij],h⟩
  let u := T (e l) i / T (e j) i
  refine ⟨e l - u • e j,?_,by simp [e,ij,il],?_⟩
  · intro z
    have eq := congrFun z l
    simp [e,jl.symm] at eq
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h,sub_self]

theorem length_scalar (B : QuaternionModel F D) (d : I → Fˣ) (x : I → D) :
    ∃ a : F, (B.hermitian d).h x x = algebraMap F D a := by
  refine ⟨∑ i, (d i).val * B.nrd (x i),?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,nrd_scalar,← mul_assoc,Algebra.commutes]

theorem multiplier_norm (hd : B.definite) (norm : B.NormTheorem)
    (i j l : I) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (pos : ∀ r, r ≠ i → d r = 1)
    (T : (I → D) ≃ₗ[D] (I → D)) {s : Fˣ}
    (sim : ∀ x y, (B.hermitian d).h (T x) (T y) = s.val • (B.hermitian d).h x y) :
    ∃ b : Dˣ, b.val * star b.val = algebraMap F D s.val := by
  obtain ⟨x,nx,z,tz⟩ := common_positive_vector i j l ij il jl T
  obtain ⟨a,h⟩ := B.length_scalar d x
  have tt : (B.hermitian d).h (T x) (T x) = algebraMap F D (s.val*a) := by
    rw [sim,h,Algebra.smul_def,map_mul]
  have positive (σ : F →+* ℝ) : 0 < σ s.val := by
    have good (y : I → D) (hy : y i = 0) (r : I) (ne : y r ≠ 0) : 0 < σ (d r).val := by
      rw [pos r (fun e => ne (e.symm ▸ hy)),Units.val_one,map_one]
      exact zero_lt_one
    have ha := positive_on_support hd x nx (good x z) a h
    have ht := positive_on_support hd (T x) (fun e => nx (T.injective (e.trans (map_zero T).symm))) (good (T x) tz) _ tt
    rw [map_mul] at ht
    exact pos_of_mul_pos_left ht ha.le
  obtain ⟨b,hb⟩ := norm s.val s.ne_zero positive
  have e := (B.nrd_scalar b).symm.trans (congrArg (algebraMap F D) hb)
  have nb : b ≠ 0 := by
    intro z
    rw [z,zero_mul] at e
    exact s.ne_zero ((map_eq_zero_iff (algebraMap F D) (algebraMap F D).injective).mp e.symm)
  exact ⟨Units.mk0 b nb,e⟩

end
end ACSP.Hermitian.QuaternionModel
