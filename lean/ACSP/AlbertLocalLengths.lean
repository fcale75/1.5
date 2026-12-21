import ACSP.AlbertCornerRegular
import ACSP.FiniteQuaternionNorm

/-! # Lengths represented by the orthogonal complement at a finite place -/
namespace ACSP.Cayley.Double.Corner
open Hermitian QuaternionAlgebra NumberField IsDedekindDomain
open scoped Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F

theorem local_lengths {O D : Type} [NonAssocRing O] [Module K O] [StarRing O] [Nontrivial O]
    [Ring D] [StarRing D] [Algebra K D] (C : Coordinates K D O)
    (M : Composition K O) (B : QuaternionModel K D) (ha : B.a ≠ 0) (hb : B.b ≠ 0)
    (u : K) (nu : u ≠ 0) : ∃ x : D, M.norm (C.incl x) = u := by
  obtain ⟨x,y,z,t,h⟩ := LocalQuaternion.finite_norm v ha hb nu
  let q : ℍ[K,B.a,B.b] := ⟨x,y,z,t⟩
  have eq : (q * star q).re = u := by
    simp only [q,re_mul,re_star,imI_star,imJ_star,imK_star]
    linear_combination h
  let a := B.equiv.symm q
  have norm : a * star a = u • (1:D) := by
    apply B.equiv.injective
    rw [map_mul,B.conj,show B.equiv a = q from B.equiv.apply_symm_apply q,
      mul_star_eq_coe,eq,map_smul,map_one,← Algebra.algebraMap_eq_smul_one]
    rfl
  refine ⟨a,?_⟩
  apply smul_left_injective K (one_ne_zero : (1:O) ≠ 0)
  dsimp only
  rw [← M.norm_eq,C.incl_star,C.incl_mul,norm,map_smul,C.incl_one]

end
end ACSP.Cayley.Double.Corner
