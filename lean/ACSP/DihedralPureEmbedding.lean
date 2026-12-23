import ACSP.DihedralLocalEmbedding

/-! # Embedding the imaginary quadratic field by the ternary norm form -/
namespace ACSP.LocalQuaternion
open Hermitian Module IsLocalRing
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum QuadraticForms QuaternionModel
open scoped Quaternion
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D] (B : QuaternionModel ℚ D)
    {r n : ℕ} [Fact r.Prime] [Fact (2 < r)] (hd : B.definite)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ), B.divisionAt v → (r : 𝓞 ℚ) ∈ v.asIdeal)

include ram hd in
theorem pure_embedding (pos : 0 < n) (ns : ¬ IsSquare (-(n : ZMod r))) :
    ∃ u : D, star u = -u ∧ u*u = -(n : D) := by
  have value : Three (-B.a) (-B.b) (B.a*B.b) (n : ℚ) := by
    refine ternary_everywhere (neg_ne_zero.mpr B.first_ne) (neg_ne_zero.mpr B.second_ne)
      (by positivity) (fun σ => by rw [map_neg]; exact neg_pos.mpr (hd σ).1)
      (fun σ => by rw [map_natCast]; positivity) ?_
    intro v
    rw [map_neg,map_neg,map_mul,map_natCast]
    exact local_pure_value v ((map_ne_zero _).mpr B.first_ne)
      ((map_ne_zero _).mpr B.second_ne) (ram v) ns
  obtain ⟨x,y,z,eq⟩ := value
  let w : ℍ[ℚ,B.a,B.b] := ⟨0,x,y,z⟩
  let u := B.equiv.symm w
  have e : B.equiv u = w := B.equiv.apply_symm_apply _
  have pure : star u = -u := by
    apply B.equiv.injective
    rw [B.conj,map_neg,e]
    ext <;> simp [w]
  have norm : B.nrd u = n := by
    rw [B.nrd_formula,e,neg_mul_neg]
    change (0:ℚ)^2 + -B.a*x^2 + -B.b*y^2 + B.a*B.b*z^2 = n
    linear_combination eq
  exact ⟨u,pure,by rw [pure_square B pure,norm,map_neg,map_natCast]⟩

include ram hd in
theorem auxiliary_element (bound : ℕ) :
    ∃ (p n : ℕ) (u : D), bound < p ∧ 3 < p ∧ r < p ∧ p.Prime ∧
      0 < n ∧ p = 1 + 4*n ∧ ¬ IsSquare (1 - (p : ZMod r)) ∧
      star u = -u ∧ u*u = -(n : D) := by
  obtain ⟨p,k,hb,h3,gt,hp,hk,eq,ns,neg⟩ := Arithmetic.Dihedral.auxiliary_prime r bound
  obtain ⟨u,pure,h⟩ := pure_embedding B hd ram hk neg
  exact ⟨p,k,u,hb,h3,gt,hp,hk,eq,ns,pure,h⟩

end
end ACSP.LocalQuaternion
