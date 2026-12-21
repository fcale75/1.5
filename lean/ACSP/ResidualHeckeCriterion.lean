import ACSP.ResidualHeckeWild

/-! # A residual criterion for compatibility on wild inertia

Given a representation with the prescribed good Euler factors, matching
the residual polynomials is equivalent to the characteristic-zero
comparison. In the forward direction one can take the reduction of any
stable lattice in that representation. -/
namespace ACSP.LocalGroups.HeckeDataAt
open NumberField IsDedekindDomain Matrix Filter FiniteIdeles QuadraticForms
open Hecke Hecke.Wild LocalInertia Arithmetic.FiniteIsometries Hermitian OddDivision
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F k : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
local notation "L" => v.adicCompletion F

variable {S : HeckeDataAt v} {e : K ≃+* ℂ}
    {ρ : Galois F →* GL (Fin 2) K}

theorem atGood.trace_action (h : S.atGood e ρ) (matchAt : S.atWild e)
    (w : wild L) : (S.wildOverTwo e w).val.trace =
      (ρ ((R).decomposition v w.val)).val.trace := by
  obtain ⟨τ,ct,tr,localTr⟩ := matchAt
  have same : ∀ᶠ q in cofinite, (τ ((R).frob q)).val.trace = (ρ ((R).frob q)).val.trace := by
    filter_upwards [tr,S.almost] with q ht hq
    exact e.injective (ht.trans (h.values hq).1.symm)
  have eq := localTr w
  rw [same_frobenius_trace h.1 ct same] at eq
  have he := congrArg e.symm eq
  rw [e.symm_apply_apply,Matrix.trace_fin_two,map_add] at he
  rw [Matrix.trace_fin_two]
  exact he

theorem atGood.residual (h : S.atGood e ρ) (matchAt : S.atWild e)
    (π : order (PadicAlgCl 2) →+* k) : S.residualMatch e π := by
  let M := integralModel ρ h.1
  refine ⟨M.modRep π,M.modRep_lc π,?_,?_⟩
  · filter_upwards [S.almost] with q hq
    intro _
    obtain ⟨tr,det⟩ := h.values hq
    rw [← tr,← det,e.symm_apply_apply,e.symm_apply_apply]
    exact M.reduces π _
  intro g
  let δ := ((R).decomposition v).comp (wild L).subtype
  have tr (w : wild L) : (S.wildOverTwo e w).val.trace = ((ρ.comp δ) w).val.trace :=
    h.trace_action matchAt w
  have pow := tr (g^2)
  rw [_root_.map_pow,_root_.map_pow,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val] at pow
  have det : (S.wildOverTwo e g).val.det = ((ρ.comp δ) g).val.det := by
    apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
    rw [twice_det,twice_det,tr,pow]
  unfold ReducesPolynomial
  rw [tr,det]
  exact M.reduces π _

theorem atGood.wild_iff (h : S.atGood e ρ) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (π : order (PadicAlgCl 2) →+* k) : S.atWild e ↔ S.residualMatch e π :=
  ⟨fun b => h.residual b π,fun b => h.wild_of_residual b odd⟩

end
end ACSP.LocalGroups.HeckeDataAt
