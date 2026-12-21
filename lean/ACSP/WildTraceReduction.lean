import ACSP.ResidualHeckeWild
import ACSP.TraceAtPrimes

/-! # Wild trace compatibility supplies the residual comparison

Identify the two characteristic-zero traces by density before taking
the determinant. This avoids dividing by two in the residue field. -/
namespace ACSP.LocalGroups.HeckeDataAt
open NumberField IsDedekindDomain Matrix Filter FiniteIdeles QuadraticForms
open Hecke.Wild LocalInertia Arithmetic.FiniteIsometries Hermitian OddDivision
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F k : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
local notation "L" => v.adicCompletion F

variable {S : HeckeDataAt v} {e : K ≃+* ℂ}
    {ρ : Galois F →* GL (Fin 2) K}

theorem atGood.residual_of_wild (h : S.atGood e ρ) (m : S.atWild e)
    (π : order (PadicAlgCl 2) →+* k) : S.residualMatch e π := by
  obtain ⟨τ,ct,tr,matchAt⟩ := m
  have agree : ∀ᶠ q in cofinite, (τ ((R).frob q)).val.trace = (ρ ((R).frob q)).val.trace := by
    filter_upwards [tr,S.almost] with q ht hq
    exact e.injective (ht.trans (h.values hq).1.symm)
  let δ := ((R).decomposition v).comp (wild L).subtype
  have eq (g : wild L) : (S.wildOverTwo e g).val.trace = ((ρ.comp δ) g).val.trace := by
    have a := congrArg e.symm (matchAt g)
    rw [e.symm_apply_apply,same_frobenius_trace h.1 ct agree,Matrix.trace_fin_two,map_add] at a
    rw [Matrix.trace_fin_two]
    exact a
  have nz : ((ρ.comp δ) 1).val.trace ≠ 0 := by
    rw [map_one,Units.val_one,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat]
    exact two_ne_zero
  let M := Hecke.integralModel ρ h.1
  refine ⟨M.modRep π,M.modRep_lc π,?_,?_⟩
  · filter_upwards [S.almost] with q hq
    intro _
    obtain ⟨t,d⟩ := h.values hq
    rw [← t,← d,e.symm_apply_apply,e.symm_apply_apply]
    exact M.reduces π _
  intro g
  unfold ReducesPolynomial
  rw [eq g,det_of_traces eq nz g]
  exact M.reduces π (δ g)

theorem atGood.wild_iff_residual (h : S.atGood e ρ)
    (π : order (PadicAlgCl 2) →+* k) (odd : (2 : 𝓞 F) ∉ v.asIdeal) :
    S.atWild e ↔ S.residualMatch e π :=
  ⟨fun m => h.residual_of_wild m π,fun m => h.wild_of_residual m odd⟩

end
end ACSP.LocalGroups.HeckeDataAt
