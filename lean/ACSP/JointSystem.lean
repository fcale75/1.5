import ACSP.Hecke

/-!
# Lifting the Hecke system together with the prescribed characters

Use every local translation as an additional operator. Subtract
any lift of the desired residual eigenvalue before applying the
finite product argument. No choice of lifts has to be multiplicative.
-/
namespace ACSP.Hecke
variable {R k L V Q I K : Type} [CommRing R] [Field k] [Field K]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module k V]

theorem joint_system [Finite I] (σ : R →+* k) (surj : Function.Surjective σ) (ι : R →+* K)
    (red : L →ₛₗ[σ] V) (T : Q → L →ₗ[R] L) (t : Q → V →ₗ[k] V)
    (reduce : ∀ q z, red (T q z) = t q (red z))
    (coord : I → L →ₛₗ[ι] K) (eig : I → Q → R)
    (eigen : ∀ i q z, coord i (T q z) = ι (eig i q) * coord i z)
    (sep : ∀ z, (∀ i, coord i z = 0) → z = 0)
    (v : L) (nonzero : red v ≠ 0) (a : Q → k)
    (char : ∀ q, t q (red v) = a q • red v) :
    ∃ i, coord i v ≠ 0 ∧ ∀ q, σ (eig i q) = a q := by
  choose b hb using fun q => surj (a q)
  let U := fun q => T q - b q • (LinearMap.id : L →ₗ[R] L)
  let u := fun q => t q - a q • (LinearMap.id : V →ₗ[k] V)
  have reduce' (q z) : red (U q z) = u q (red z) := by
    simp only [U,u,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      map_sub,map_smulₛₗ,reduce,hb]
  have eq (i q z) : coord i (U q z) = ι (eig i q - b q) * coord i z := by
    simp only [U,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,
      map_smulₛₗ,eigen,smul_eq_mul,sub_mul]
  obtain ⟨i,ni,h⟩ := find_system σ ι red U u reduce' coord (fun i q => eig i q - b q)
    eq sep v nonzero (fun q => by simp [u,char])
  refine ⟨i,ni,fun q => ?_⟩
  have e := h q
  rwa [map_sub,hb,sub_eq_zero] at e

end ACSP.Hecke
