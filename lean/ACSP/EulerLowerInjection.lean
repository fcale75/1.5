import ACSP.EulerOrbitMatrix
namespace ACSP.Polarization.Euler
open Module
noncomputable section
variable {k R G S T V W : Type} [Field k] [CommRing R] [IsDomain R]
    [Fintype G] [DecidableEq G]
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (σ : G → R →+* R) (b : G → R)
    (det : (Matrix.of fun g i => σ g (b i)).det ≠ 0)
    (c : T →+ R) (d : W →+ R) (L : G → T →ₗ[k] W)
    (ci : Function.Injective c) (prod : ∀ i t, d (L i t) = b i * c t)

include det ci prod in
theorem lower_injection [Module.Finite k S] [Module.Finite k W]
    (p : S →ₗ[k] T) (pi : Function.Injective p)
    (fixed : ∀ g s, σ g (c (p s)) = c (p s)) :
    Fintype.card G * finrank k S ≤ finrank k W := by
  let u : (G → S) →ₗ[k] W := ∑ i : G, (L i).comp (p.comp (LinearMap.proj i))
  have hu : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro a ha
    have e := congrArg d ha
    simp only [u,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      map_sum,prod,map_zero] at e
    let A := Matrix.of fun g i => σ g (b i)
    have eq : A.mulVec (fun i => c (p (a i))) = A.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext g
      have h := congrArg (σ g) e
      simp only [map_sum,map_mul,fixed,map_zero] at h
      exact h
    have z := Matrix.mulVec_injective_of_det_ne_zero det eq
    funext i
    apply pi
    apply ci
    rw [Pi.zero_apply,map_zero,map_zero]
    exact congrFun z i
  have le := LinearMap.finrank_le_finrank_of_injective hu
  simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul] using le

end
end ACSP.Polarization.Euler
