import ACSP.EmbeddingPrime
import ACSP.FiniteIdeles

/-!
# Units at the prime determined by a p-adic embedding

An element whose image has norm one is a unit at this place. Distinct embeddings give distinct
prime ideals by approximation of a single value by rationals.
-/
namespace ACSP.Auxiliary.EmbeddingPrime
open NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem of_norm_one (σ : F →+* ℚ_[p]) (x : F) (h : ‖σ x‖ = 1) :
    (place σ).valuation F x = 1 := by
  have step (n : 𝓞 F) (hn : ‖σ (algebraMap (𝓞 F) F n)‖ = 1) :
      (place σ).valuation F (algebraMap (𝓞 F) F n) = 1 :=
    (valuation_eq_one_iff_notMem _).mpr fun e => hn.not_lt ((mem σ n).mp e)
  obtain ⟨n,d,hd⟩ := (place σ).exists_primeCompl_mul_eq_or_mul_eq x
  have u := unit σ d.val d.property
  have v := step d.val u
  rcases hd with e|e
  · have w := congrArg (fun a => ‖σ a‖) e
    rw [map_mul,norm_mul,h,u,one_mul] at w
    have f := congrArg ((place σ).valuation F) e
    rw [map_mul,v,step _ w.symm,mul_one] at f
    exact f
  have w := congrArg (fun a => ‖σ a‖) e
  rw [map_mul,norm_mul,h,u,one_mul] at w
  have f := congrArg ((place σ).valuation F) e
  rw [map_mul,v,step _ w,mul_one] at f
  exact f

theorem distinct {σ τ : F →+* ℚ_[p]} (ne : σ ≠ τ) : place σ ≠ place τ := by
  obtain ⟨x,hx⟩ : ∃ x, σ x ≠ τ x := by
    by_contra! e
    exact ne (RingHom.ext e)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    (Padic.norm_p_lt_one (p := p))
  let r := ‖(p : ℚ_[p])^n‖
  have pos : 0 < r := norm_pos_iff.mpr (pow_ne_zero n
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have op : IsOpen {y : ℚ_[p] | r < ‖σ x - y‖ ∧ ‖τ x - y‖ < r} :=
    (isOpen_lt continuous_const (continuous_const.sub continuous_id).norm).inter
      (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const)
  obtain ⟨a,h,k⟩ := (Padic.denseRange_ratCast p).exists_mem_open op
    ⟨τ x,by simpa [r,norm_pow] using And.intro hn pos⟩
  apply separate σ (τ := τ) (x := (x - (a : F)) / (p : F)^n)
  · rw [map_div₀,map_sub,map_ratCast,map_pow,map_natCast,norm_div,one_lt_div pos]
    exact h
  rw [map_div₀,map_sub,map_ratCast,map_pow,map_natCast,norm_div,div_lt_one pos]
  exact k

end
end ACSP.Auxiliary.EmbeddingPrime
