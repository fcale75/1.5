import ACSP.EulerLowerInjection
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
theorem upper_injection [Group G] [Module.Finite k V]
    (one : ∀ a, σ 1 a = a) (p : V →ₗ[k] W) (pi : Function.Injective p)
    (act : G → W →ₗ[k] W) (compat : ∀ g w, d (act g w) = σ g (d w))
    (desc : ∀ w, ∃ v, p v = ∑ g, act g w) :
    finrank k T ≤ Fintype.card G * finrank k V := by
  obtain ⟨q,hq⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr pi)
  let tr : W →ₗ[k] V := q.comp (∑ g, act g)
  have tr_apply (w : W) : p (tr w) = ∑ g, act g w := by
    obtain ⟨v,hv⟩ := desc w
    simp only [tr,LinearMap.comp_apply,LinearMap.sum_apply,← hv]
    exact congrArg p (DFunLike.congr_fun hq v)
  let u : T →ₗ[k] (G → V) := LinearMap.pi fun i => tr.comp (L i)
  have hu : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro t ht
    let A := Matrix.of fun g i => σ g (b i)
    have eq : A.transpose.mulVec (fun g => σ g (c t)) = A.transpose.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext i
      have hi : tr (L i t) = 0 := congrFun ht i
      have e := tr_apply (L i t)
      rw [hi,map_zero] at e
      have h := congrArg d e.symm
      simp only [map_sum,compat,prod,map_mul,map_zero] at h
      exact h
    have dn : A.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact det
    have z := Matrix.mulVec_injective_of_det_ne_zero dn eq
    apply ci
    rw [map_zero,← one (c t)]
    exact congrFun z 1
  have le := LinearMap.finrank_le_finrank_of_injective hu
  simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul] using le

end
end ACSP.Polarization.Euler
