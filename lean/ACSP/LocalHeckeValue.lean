import ACSP.TameAttachment

/-! # Evaluating a local spherical sum for any uniformizer and residue representatives -/
namespace ACSP.LocalGroups.Norms
open NumberField IsDedekindDomain HeightOneSpectrum Matrix FiniteIdeles ClassSet IsLocalRing
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {N : Norms (F := F) L} {U : OpenSubgroup L.H}
    {p r : HeightOneSpectrum (𝓞 F)}


open Weil Neighbor
variable {X : Type} [AddCommGroup X] [Module (PadicAlgCl 2) X] {σ : L.H →* X ≃ₗ[PadicAlgCl 2] X}
    {v : HeightOneSpectrum (𝓞 F)}


open Neighbor ClassSet.SplitCoordinates
local notation "Oᵥ" => v.adicCompletionIntegers F

theorem local_values (M : Standard L v (N.n v))
    (T : BorelTest (embedGL (N := N) M) σ)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) (sm : Picard.Smooth σ)
    {x : X} (fix : ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x)
    (π : (v.adicCompletion F)ˣ) (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ))
    [Fintype (ResidueField (Oᵥ))]
    (b : ResidueField (Oᵥ) → (Oᵥ)) (hb : ∀ u, residue (Oᵥ) (b u) = u) :
    let i := embedGL (N := N) M
    (∑ z : Option (ResidueField (Oᵥ)), σ (i (rep (O := (Oᵥ).toSubring) b z * dilation π)) x =
      ((v.asIdeal.absNorm : PadicAlgCl 2) * (T.α π).val + (T.β π).val) • x) ∧
    σ (i (GeneralLinearGroup.scalar (Fin 2) π)) x = ((T.α π).val * (T.β π).val) • x := by
  obtain ⟨U,cp,full,hx⟩ := spherical_level sm fix
  let O := v.adicCompletionIntegers F
  have int : π.val ∈ O.toSubring := by
    change Valued.v π.val ≤ 1
    rw [hπ,← WithZero.exp_zero (M := ℤ),WithZero.exp_le_exp]
    decide
  let i := (L.factor v).incl.comp M.chart.toMonoidHom
  have level (g) : i g ∈ U.toSubgroup ↔ integralGL O.toSubring g := by
    rw [← M.integral]
    refine ⟨fun h => ?_,fun h => full.incl _ h⟩
    have m : (L.factor v).proj ((L.factor v).incl (M.chart g)) ∈ L.K v :=
      full.proj _ h
    rwa [(L.factor v).left] at m
  let q := full.hecke cp (M.chart (dilation π))
  have reps (u : U.toSubgroup) : ∃ g, q.v.incl (q.v.proj u.val) = i g := by
    obtain ⟨g,hg⟩ := M.chart.surjective ((L.factor v).proj u.val)
    exact ⟨g,congrArg (L.factor v).incl hg.symm⟩
  constructor
  · refine (line_sum (O := O.toSubring) q (residue O) int (uniformizer_residue v π hπ)
      i level rfl reps b hb hx).symm.trans ?_
    rw [← LocalHamilton.residue_card]
    refine hecke_trace (O := O.toSubring) q (residue O) int (uniformizer_residue v π hπ)
      i level rfl reps T irr O.mem_or_inv_mem ?_ (residue_surjective (R := O)) hx
    intro g
    obtain ⟨m,hm⟩ := M.chart.surjective ((L.factor v).proj g)
    refine ⟨m,(i m)⁻¹*g,(mul_inv_cancel_left _ _).symm,fun h => ?_⟩
    apply Commute.symm
    apply (L.factor v).apart
    change (L.factor v).proj (((L.factor v).incl (M.chart m))⁻¹*g) = 1
    rw [map_mul,map_inv,(L.factor v).left,hm,inv_mul_cancel]
  refine scalar_formula i T irr π ?_ x
  intro g
  apply central_factor (L.factor v)
  intro u
  obtain ⟨w,rfl⟩ := M.chart.surjective u
  exact (central_scalar π w).map M.chart

end
end ACSP.LocalGroups.Norms
