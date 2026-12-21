import ACSP.SymmetryHecke

/-! # The trace formula with independently chosen matrix coordinates -/
namespace ACSP.LocalGroups.Norms
open NumberField IsDedekindDomain HeightOneSpectrum Matrix FiniteIdeles ClassSet IsLocalRing
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {N : Norms (F := F) L} {U : OpenSubgroup L.H}
    {p r : HeightOneSpectrum (𝓞 F)}


open Weil Neighbor
variable {X : Type} [AddCommGroup X] [Module (PadicAlgCl 2) X]
    {σ : L.H →* X ≃ₗ[PadicAlgCl 2] X}
    {v : HeightOneSpectrum (𝓞 F)}

theorem trace_in_chart (cp : IsCompact (U : Set L.H)) (q : N.primes U p r)
    (M : Standard L q.val (N.n q.val)) (T : BorelTest (embedGL (N := N) M) σ)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    {x : X} (hx : x ∈ fixedSpace σ U.toSubgroup) :
    let a := (Standard.exists_uniformizer q.val (F := F)).choose
    ∑ g ∈ (operator cp q).S, σ g x =
      ((q.val.asIdeal.absNorm : PadicAlgCl 2) * (T.α a).val + (T.β a).val) • x := by
  dsimp only
  let v := q.val
  let O := v.adicCompletionIntegers F
  have cmp := q.property.split.some.same_operator M q.property.odd q.property.full cp hx
  refine cmp.trans ?_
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
  rw [← LocalHamilton.residue_card]
  refine hecke_trace (O := O.toSubring) (q.property.full.hecke cp M.direction) (residue O) int
    (uniformizer_residue v t ht) i level rfl ?_ T irr O.mem_or_inv_mem ?_
    (residue_surjective (R := O)) hx
  · intro u
    obtain ⟨g,hg⟩ := M.chart.surjective ((L.factor v).proj u.val)
    exact ⟨g,congrArg (L.factor v).incl hg.symm⟩
  · intro g
    obtain ⟨m,hm⟩ := M.chart.surjective ((L.factor v).proj g)
    refine ⟨m,(i m)⁻¹*g,(mul_inv_cancel_left _ _).symm,fun h => ?_⟩
    apply Commute.symm
    apply (L.factor v).apart
    change (L.factor v).proj (((L.factor v).incl (M.chart m))⁻¹*g) = 1
    rw [map_mul,map_inv,(L.factor v).left,hm,inv_mul_cancel]

end
end ACSP.LocalGroups.Norms
