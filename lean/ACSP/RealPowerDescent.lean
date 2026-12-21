import ACSP.FrobeniusPlaces
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Analysis.Complex.Basic

/-!
# A local power test over a real field

Suppose every Galois element fixes some root of X^(2n) - a.
Take a root y fixed by complex conjugation c. For any g, cg and gc
agree on one root, by the hypothesis applied to their quotient.
They agree on every root since c inverts roots of unity. Thus g(y)/y
is a real root of unity. This puts y² in the base field.
-/
namespace ACSP.FiniteIdeles
open NumberField ComplexEmbedding
open scoped ComplexConjugate
noncomputable section
variable {F : Type} [Field F]
local notation "Ω" => AlgebraicClosure F

theorem conjugation [NumberField F] [IsTotallyReal F] :
    ∃ c : Galois F, ∀ (n : ℕ), n ≠ 0 → ∀ z : Ω, z^n = 1 → c z = z⁻¹ := by
  let σ := (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom
  let _ : Algebra F ℂ := σ.toAlgebra
  let e : Ω →ₐ[F] ℂ := IsAlgClosed.lift
  let _ : Algebra Ω ℂ := e.toRingHom.toAlgebra
  have : IsScalarTower F Ω ℂ := IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  let c : ℂ →ₐ[F] ℂ :=
    { (starRingEnd ℂ) with
      commutes' := fun x => RingHom.congr_fun
        (isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal σ)) x }
  refine ⟨c.restrictNormal' Ω,?_⟩
  intro n hn z hz
  apply (algebraMap Ω ℂ).injective
  rw [map_inv₀]
  refine (c.restrictNormal_commutes Ω z).trans ?_
  exact (Complex.inv_eq_conj (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,Nat.pos_of_ne_zero hn,by rw [← map_pow,hz,map_one]⟩).norm_eq_one).symm

theorem power_descent [CharZero F] {a : F} (ha : a ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (c : Galois F) (inv : ∀ z : Ω, z^(2*n) = 1 → c z = z⁻¹)
    (fixed : ∀ g : Galois F, ∃ z : Ω, z^(2*n) = algebraMap F Ω a ∧ g z = z) :
    ∃ b : F, b^n = a := by
  let A := algebraMap F Ω a
  have nz : A ≠ 0 := (map_ne_zero (algebraMap F Ω)).mpr ha
  have ne : 2*n ≠ 0 := by omega
  obtain ⟨y,hy,cy⟩ := fixed c
  have yn : y ≠ 0 := by
    rintro rfl
    exact nz (hy.symm.trans (zero_pow ne))
  have rat : y^2 ∈ Set.range (algebraMap F Ω) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    obtain ⟨t,ht,eq⟩ := fixed ((g*c)⁻¹*(c*g))
    have comm : c (g t) = g (c t) := by
      have h := congrArg (g*c) eq
      rw [← AlgEquiv.mul_apply,mul_inv_cancel_left] at h
      exact h
    have tn : t ≠ 0 := by
      rintro rfl
      exact nz (ht.symm.trans (zero_pow ne))
    have root : (y/t)^(2*n) = 1 := by rw [div_pow,hy,ht,div_self nz]
    have real : c (g y) = g y := by
      have same : c (g (y/t*t)) = g (c (y/t*t)) := by
        rw [map_mul,map_mul,map_mul c (y/t),map_mul g (c (y/t)),comm,inv _ root,
          inv _ (show g (y/t) ^ (2*n) = 1 by rw [← map_pow,root,map_one]),map_inv₀]
      rwa [div_mul_cancel₀ _ tn,cy] at same
    have e := inv (g y/y) (by rw [div_pow,← map_pow,hy,g.commutes,div_self nz])
    rw [map_div₀,real,cy] at e
    have u : (g y/y)^2 = 1 := by
      rw [sq]
      exact (congrArg (fun z => z * (g y/y)) e).trans
        (inv_mul_cancel₀ (div_ne_zero ((map_ne_zero g).mpr yn) yn))
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero 2 yn)] at u
    rw [map_pow,u]
  obtain ⟨b,hb⟩ := rat
  refine ⟨b,(algebraMap F Ω).injective ?_⟩
  rw [map_pow,hb,← pow_mul,hy]

end
end ACSP.FiniteIdeles
