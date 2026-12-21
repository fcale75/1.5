import ACSP.HurwitzSupport
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Separating the characters of the upper shears

Off the diagonal use Bᵣₛ = Bₛᵣ = 1. On the diagonal use Bᵣᵣ = 2.
Thus the argument of the character is xᵣ xₛ in either case.
-/
namespace ACSP.Hurwitz.Words
open Module
noncomputable section
variable {P k I : Type} [Field P] [Field k] {V : Rep.{0} k H}

theorem opposite_pair {x y : Fin 3 → P}
    (same : ∀ r s, x r * x s = y r * y s) : x = y ∨ x = -y := by
  have sq (r : Fin 3) : x r = y r ∨ x r = -y r :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [pow_two,pow_two,same])
  by_cases h : ∀ r, x r = 0
  · left
    funext i
    rcases sq i with e | e
    · exact e
    rw [h] at e ⊢
    exact (neg_eq_zero.mp e.symm).symm
  push Not at h
  obtain ⟨r,hr⟩ := h
  rcases sq r with e | e
  · left
    funext i
    apply mul_left_cancel₀ hr
    rw [same,e]
  right
  funext i
  apply mul_left_cancel₀ hr
  rw [Pi.neg_apply,same,e,neg_mul_neg]

theorem move_pair {x y : Fin 3 → P} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : (Fin 3 → P) ≃ₗ[P] (Fin 3 → P), g x = y := by
  let a := LinearEquiv.toSpanNonzeroSingleton P _ x hx
  let b := LinearEquiv.toSpanNonzeroSingleton P _ y hy
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  refine ⟨g,?_⟩
  have e := hg (a 1)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at e
  simpa [a,b] using e.symm

theorem shears (b : Basis I k V) (o : I) (x : I → Fin 3 → P)
    (origin : x o = 0) (unique : ∀ i j, x i = x j ∨ x i = -x j → i = j)
    (ψ : P → k) (inj : Function.Injective ψ)
    (upper : ∀ r s, ∃ g : H, ∀ v i,
      b.repr (V.ρ g v) i = ψ (x i r * x i s) * b.repr v i)
    (levi : ∀ l : (Fin 3 → P) ≃ₗ[P] (Fin 3 → P), ∃ g : H, ∀ i j,
      l (x i) = x j → V.ρ g (b i) = b j)
    (nonzero : ∃ i, i ≠ o)
    (fourier : ∃ g : H, ∀ i, b.repr (V.ρ g (b o)) i = 1) :
    Orbits b o := by
  constructor
  · intro i j ne
    have h : ∃ r s, x i r * x i s ≠ x j r * x j s := by
      by_contra! same
      exact ne (unique _ _ (opposite_pair same))
    obtain ⟨r,s,diff⟩ := h
    obtain ⟨g,e⟩ := upper r s
    exact ⟨g,fun l => ψ (x l r * x l s),fun h => diff (inj h),e⟩
  · intro i j hi hj
    have nz (l : I) (ne : l ≠ o) : x l ≠ 0 := fun e => ne (unique _ _ (.inl (e.trans origin.symm)))
    obtain ⟨l,e⟩ := move_pair (nz i hi) (nz j hj)
    obtain ⟨g,h⟩ := levi l
    exact ⟨g,h i j e⟩
  obtain ⟨i,hi⟩ := nonzero
  obtain ⟨g,h⟩ := fourier
  exact ⟨g,i,hi,by rw [h]; exact one_ne_zero⟩

end
end ACSP.Hurwitz.Words
