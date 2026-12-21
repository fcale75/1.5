import ACSP.ScalarSwan

/-! # How much of the determinant is needed at an odd place? -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Filter Topology Matrix QuadraticForms LocalInertia
open Hecke Hecke.Wild OddDivision Arithmetic.FiniteIsometries Hermitian
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F k : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    {v : HeightOneSpectrum (𝓞 F)} {s : ℕ}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
local notation "L" => v.adicCompletion F
variable {π : order (PadicAlgCl 2) →+* k}
    {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
    {σ : Galois F →* GL (Fin 2) k}

omit [CharP k 2] in
theorem odd_order_mod (lc : IsLocallyConstant σ) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    {g : Galois F} (hg : g ∈ (R).wild v) : ∃ m : ℕ, Odd m ∧ σ g ^ m = 1 := by
  obtain ⟨x,hx,rfl⟩ := hg
  have hp := below_prime v
  have un := FrobeniusPlaces.norm_natural hp (below_mem v)
  have near := (lc.comp_continuous ((R).decomposition_continuous v)).eventually_eq 1
  simp only [Function.comp_apply,map_one] at near
  obtain ⟨j,hj⟩ := wild_power hx hp un _ near
  refine ⟨below v ^ j,(odd_below odd).pow,?_⟩
  rw [← _root_.map_pow,← _root_.map_pow]
  exact hj

omit [CharP k 2] in
theorem wild_det_one (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) {g : Galois F} (hg : g ∈ (R).wild v)
    {b : k} (red : Reduces π (ρ g).val.det b) : (ρ g).val.det = 1 ↔ b = 1 := by
  have one : Reduces π 1 1 := by simpa using Reduces.cast π 1
  constructor
  · intro e
    rw [e] at red
    exact red.unique one
  rintro rfl
  obtain ⟨m,hm,pow⟩ := residual_wild_order (below_prime v) (odd_below odd) (below_mem v) ct ⟨g,hg⟩
  apply torsion_near_one (m := m) _ _ (red.near one)
  · rw [← map_natCast (algebraMap ℚ_[2] (PadicAlgCl 2)),PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_two_left.mpr hm)
  rw [← det_pow,← Units.val_pow_eq_pow_val,pow,Units.val_one,det_one]

/-- Only when the trace vanishes identically do we need additional data.
Even then it suffices to compare the kernels of the two determinants on
wild inertia at this one prime. -/
theorem TraceAtPrimes.swan_iff (h : TraceAtPrimes π ρ σ)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (lc : IsLocallyConstant σ) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (exceptional : (∀ g, (σ g).val.trace = 0) →
      ∀ g ∈ (R).wild v, (ρ g).val.det = 1 ↔ (σ g).val.det = 1) :
    Swan (ρ.comp ((R).decomposition v)) s ↔ Swan (σ.comp ((R).decomposition v)) s := by
  by_cases z : ∀ g, (σ g).val.trace = 0
  · let M := integralModel ρ ct
    refine (model_swan_iff π M ct odd).trans ?_
    have same (x : Gal(AlgebraicClosure L/L)) (hx : x ∈ wild L) (y : Fin 2 → k) :
        ((M.modRep π).comp ((R).decomposition v) x).val *ᵥ y = y ↔
          (σ.comp ((R).decomposition v) x).val *ᵥ y = y := by
      let g := (R).decomposition v x
      have hg : g ∈ (R).wild v := ⟨x,hx,rfl⟩
      have tr := ((M.reduces π g).1.unique (h.all ct lc g)).trans (z g)
      have d := (wild_det_one ct odd hg (M.reduces π g).2).symm.trans (exceptional z g hg)
      rw [MonoidHom.comp_apply,MonoidHom.comp_apply,scalar_fixed_vector tr
        (odd_order_mod (M.modRep_lc π) odd hg),scalar_fixed_vector (z g)
        (odd_order_mod lc odd hg),d]
    exact ⟨fun a => a.of_fixed same,fun b => b.of_fixed (fun x hx y => (same x hx y).symm)⟩
  push Not at z
  obtain ⟨x,nz⟩ := z
  exact (h.polynomial ct lc nz).swan_iff ct lc odd

end
end ACSP.FiniteIdeles
