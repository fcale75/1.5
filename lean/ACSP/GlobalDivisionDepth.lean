import ACSP.SingleSpherical
import ACSP.GaloisDepthConductor
import ACSP.CocompactConjugation

/-! # Computing local depth directly on the automorphic representation -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero ClassSet Weil
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D) {k : Type} [Field k]
    {E : Type} [AddCommGroup E] [Module k E] {τ : Dˣ →* E ≃ₗ[k] E}
    {d : Dˣ} {n : ℕ}

open Detection
variable {A X : Type} [Group A] [TopologicalSpace A] [AddCommGroup X] [Module k X]
    {j : Factor Dˣ A} {σ : A →* X ≃ₗ[k] X}

theorem global_depth_set [Nontrivial E]
    (ir : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) (fac : IsTensorFactor j σ τ) :
    depthSet C (σ.comp j.incl) = depthSet C τ := by
  obtain ⟨i,p,left,act,_⟩ := fac.summand
  ext r
  constructor
  · rintro ⟨pos,x,nx,fix⟩
    let W : Submodule k X := {
      carrier := {z | ∀ a : Dˣ, beyond C r a → σ (j.incl a) z = z}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun {z w} hz hw a ha => by rw [map_add,hz a ha,hw a ha]
      smul_mem' := fun c z hz a ha => by rw [map_smul,hz a ha] }
    have st : Stable σ W := by
      intro g z hz a ha
      change σ (j.incl a) (σ g z) = σ g z
      have eq : g⁻¹ * j.incl a * g = j.incl ((j.proj g)⁻¹*a*j.proj g) := by
        simpa only [map_inv,inv_inv] using j.conjugate_incl g⁻¹ a
      rw [← LinearEquiv.mul_apply,← map_mul,
        show j.incl a * g = g * (g⁻¹ * j.incl a * g) by group,eq,map_mul,
        LinearEquiv.mul_apply,hz _ (beyond_conjugate C ha _)]
    have full := ir W st ((Submodule.ne_bot_iff _).mpr ⟨x,fix,nx⟩)
    obtain ⟨y,ny⟩ := exists_ne (0:E)
    refine ⟨pos,y,ny,fun a ha => left.injective ?_⟩
    have mem : i y ∈ W := by rw [full]; trivial
    exact (act a y).symm.trans (mem a ha)
  rintro ⟨pos,y,ny,fix⟩
  refine ⟨pos,i y,fun e => ny (left.injective (e.trans (map_zero i).symm)),fun g hg => ?_⟩
  exact (act g y).trans (congrArg i (fix g hg))

end
end ACSP.OddDivision
