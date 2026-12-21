import ACSP.PureGram
import Mathlib.Algebra.QuaternionBasis

/-! # Hamilton generators from orthogonal pure quaternions -/
namespace ACSP.Ternary
open Matrix QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F : Type} [Field F] {a b : F}

def imaginary (a b : F) (x : Vec F) : ℍ[F,a,b] := ⟨0,x 0,x 1,x 2⟩

theorem imaginary_square (x : Vec F) (h : q (pureGram a b) x = 1) :
    imaginary a b x * imaginary a b x = -1 := by
  rw [pure_q] at h
  ext <;> simp [imaginary]
  · linear_combination -h
  all_goals ring

theorem imaginary_orthogonal (x y : Vec F)
    (h : x ⬝ᵥ (pureGram a b *ᵥ y) = 0) :
    imaginary a b y * imaginary a b x = -(imaginary a b x * imaginary a b y) := by
  simp [pureGram,mulVec,dotProduct,Fin.sum_univ_three] at h
  ext <;> simp [imaginary]
  · linear_combination -2*h
  all_goals ring

/-- The first two columns give two anticommuting square roots of minus one. -/
def generators (P : Mat F) (e : Pᵀ * pureGram a b * P = 1) :
    QuaternionAlgebra.Basis ℍ[F,a,b] (-1:F) 0 (-1:F) := by
  let x : Vec F := fun k => P k 0
  let y : Vec F := fun k => P k 1
  have hx : q (pureGram a b) x = 1 :=
    (entry (pureGram a b) P 0 0).symm.trans (by rw [e]; rfl)
  have hy : q (pureGram a b) y = 1 :=
    (entry (pureGram a b) P 1 1).symm.trans (by rw [e]; rfl)
  have ortho : x ⬝ᵥ (pureGram a b *ᵥ y) = 0 :=
    (entry (pureGram a b) P 0 1).symm.trans (by rw [e]; rfl)
  refine ⟨imaginary a b x,imaginary a b y,imaginary a b x * imaginary a b y,?_,?_,rfl,?_⟩
  · simpa using imaginary_square x hx
  · simpa using imaginary_square y hy
  · simpa using imaginary_orthogonal x y ortho

theorem injective_hamilton (σ : F →+* ℝ)
    (f : ℍ[F,(-1:F),(-1:F)] →ₐ[F] ℍ[F,a,b]) : Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have eq : (x * star x).re = 0 := by
    apply (algebraMap F ℍ[F,a,b]).injective
    rw [← f.commutes,map_zero]
    change f (QuaternionAlgebra.coe (x * star x).re) = 0
    rw [← mul_star_eq_coe,map_mul,hx,zero_mul]
  have z := congrArg σ eq
  simp only [re_mul,re_star,imI_star,imJ_star,imK_star,map_one,map_neg,map_zero,
    map_add,map_mul,map_sub] at z
  ext <;> apply σ.injective <;> simp only [re_zero,imI_zero,imJ_zero,imK_zero,map_zero] <;>
    nlinarith [sq_nonneg (σ x.re),sq_nonneg (σ x.imI),sq_nonneg (σ x.imJ),sq_nonneg (σ x.imK)]

theorem hamilton_equiv (σ : F →+* ℝ) (P : Mat F) (e : Pᵀ * pureGram a b * P = 1) :
    Nonempty (ℍ[F,a,b] ≃ₐ[F] ℍ[F,(-1:F),(-1:F)]) := by
  let f := (generators P e).liftHom
  have inj := injective_hamilton σ f
  have sur : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (by rw [QuaternionAlgebra.finrank_eq_four,QuaternionAlgebra.finrank_eq_four])).mp inj
  exact ⟨(AlgEquiv.ofBijective f ⟨inj,sur⟩).symm⟩

end
end ACSP.Ternary
