import ACSP.SphericalValuation

/-! # Existence of an inducing functional at every good prime -/
namespace ACSP.LocalGroups.Norms
open NumberField IsDedekindDomain HeightOneSpectrum Matrix FiniteIdeles ClassSet IsLocalRing
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {N : Norms (F := F) L} {U : OpenSubgroup L.H}
    {p r : HeightOneSpectrum (𝓞 F)}


open Weil Neighbor
variable {k X : Type} [Field k] [AddCommGroup X] [Module k X] {σ : L.H →* X ≃ₗ[k] X}
    {v : HeightOneSpectrum (𝓞 F)}


open WithZero Filter
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero

theorem borel_at_good [CharZero k] [IsAlgClosed k]
    (sm : Picard.Smooth σ) (ad : Admissible σ)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (cp : IsCompact (U : Set L.H)) (q : N.primes U p r)
    (exist : ∃ x ∈ fixedSpace σ U.toSubgroup, x ≠ 0) :
    Nonempty (BorelTest (embedGL (N := N) q.property.split.some) σ) := by
  have := ad U cp
  obtain ⟨x,a,hx,nx,eig⟩ := hecke_eigen exist (operator cp q)
  obtain ⟨l,nl,hl⟩ := compact_functional cp sm hx nx
  let v := q.val
  let O := v.adicCompletionIntegers F
  let M := q.property.split.some
  let t := (Standard.exists_uniformizer v).choose
  have ht : Valued.v t.val = WithZero.exp (-1 : ℤ) :=
    (Standard.exists_uniformizer v).choose_spec
  have int : t.val ∈ O.toSubring := by
    change Valued.v t.val ≤ 1
    rw [ht,← WithZero.exp_zero (M := ℤ),WithZero.exp_le_exp]
    decide
  let i := (L.factor v).incl.comp M.chart.toMonoidHom
  have level (g) : i g ∈ U.toSubgroup ↔ integralGL O.toSubring g := by
    rw [← M.integral]
    refine ⟨fun h => ?_,fun h => q.property.full.incl _ h⟩
    have m : (L.factor v).proj ((L.factor v).incl (M.chart g)) ∈ L.K v :=
      q.property.full.proj _ h
    rwa [(L.factor v).left] at m
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite (ResidueField O)

  choose b hb using (residue_surjective (R := O))
  have full (u : U.toSubgroup) : ∃ g,
      (L.factor v).incl ((L.factor v).proj u.val) = i g := by
    obtain ⟨g,hg⟩ := M.chart.surjective ((L.factor v).proj u.val)
    exact ⟨g,congrArg (L.factor v).incl hg.symm⟩
  have e := line_sum (O := O.toSubring) (operator cp q) (residue O) int
    (uniformizer_residue v t ht) i level rfl full b hb hx
  rw [e] at eig
  refine Neighbor.inducing (i := i) irr O.mem_or_inv_mem ?_ nx
    (fun g hg => hx _ ((level g).mpr hg)) eig ?_
    (contract_uniformizer t ht) (generator_uniformizer t ht) l nl
    (fun u hu => hl _ ((level _).mpr (shear_integral hu)))
  · intro g
    obtain ⟨m,hm⟩ := M.chart.surjective ((L.factor v).proj g)
    refine ⟨m,(i m)⁻¹*g,(mul_inv_cancel_left _ _).symm,fun h => ?_⟩
    apply Commute.symm
    apply (L.factor v).apart
    change (L.factor v).proj (((L.factor v).incl (M.chart m))⁻¹*g) = 1
    rw [map_mul,map_inv,(L.factor v).left,hm,inv_mul_cancel]

  · intro u
    apply scalar_action irr exist
    apply central_factor (L.factor v)
    intro y
    obtain ⟨w,rfl⟩ := M.chart.surjective y
    exact (central_scalar u w).map M.chart

end
end ACSP.LocalGroups.Norms
