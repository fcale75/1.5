import ACSP.NeighborDegree
import ACSP.CompletedResidue

/-! # Degree of the Hecke operator at a good prime -/
namespace ACSP.LocalGroups.Norms
open NumberField IsDedekindDomain HeightOneSpectrum Matrix FiniteIdeles ClassSet IsLocalRing
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {N : Norms (F := F) L} {U : OpenSubgroup L.H}
    {p r : HeightOneSpectrum (𝓞 F)}

theorem uniformizer_residue (v : HeightOneSpectrum (𝓞 F)) (π : (v.adicCompletion F)ˣ)
    (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ)) (x : v.adicCompletionIntegers F) :
    π.inv * x.val ∈ v.adicCompletionIntegers F ↔ residue _ x = 0 := by
  change Valued.v (π.inv * x.val) ≤ 1 ↔ _
  have nz : Valued.v π.val ≠ 0 := by rw [hπ]; exact WithZero.exp_ne_zero
  rw [LocalHamilton.small,show π.inv = π.val⁻¹ from Units.val_inv_eq_inv_val π,
    map_mul,map_inv₀,inv_mul_le_iff₀ (zero_lt_iff.mpr nz),mul_one,hπ]
  by_cases h : Valued.v x.val = 0
  · simp [h]
  rw [← WithZero.exp_log h,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp,WithZero.exp_le_exp]
  omega

theorem degree (cp : IsCompact (U : Set L.H)) (q : N.primes U p r) :
    (operator cp q).S.card = q.val.asIdeal.absNorm + 1 := by
  let v := q.val
  let O := v.adicCompletionIntegers F
  let M := q.property.split.some
  let π := (Standard.exists_uniformizer v).choose
  have hπ : Valued.v π.val = WithZero.exp (-1 : ℤ) :=
    (Standard.exists_uniformizer v).choose_spec
  have int : π.val ∈ O.toSubring := by
    change Valued.v π.val ≤ 1
    rw [hπ,← WithZero.exp_zero (M := ℤ),WithZero.exp_le_exp]
    decide
  let i := (L.factor v).incl.comp M.chart.toMonoidHom
  have level (g) : i g ∈ U.toSubgroup ↔ integralGL O.toSubring g := by
    rw [← M.integral]
    refine ⟨fun h => ?_,fun h => q.property.full.incl _ h⟩
    have m : (L.factor v).proj ((L.factor v).incl (M.chart g)) ∈ L.K v :=
      q.property.full.proj _ h
    rwa [(L.factor v).left] at m
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  rw [← LocalHamilton.residue_card]
  refine Neighbor.degree (O := O.toSubring) (operator cp q) (residue O) int
    (uniformizer_residue v π hπ) i level rfl ?_ (residue_surjective (R := O))
  intro u
  obtain ⟨g,hg⟩ := M.chart.surjective ((L.factor v).proj u.val)
  refine ⟨g,?_⟩
  exact congrArg (L.factor v).incl hg.symm

end
end ACSP.LocalGroups.Norms
