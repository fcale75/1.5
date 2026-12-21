import ACSP.QuaternionHecke

/-!
# Simultaneous eigenvectors at all good places

The family of places need not be finite. Finiteness is only used for
the space of class functions.
-/
namespace ACSP.LocalGroups.Norms
open NumberField IsDedekindDomain HeightOneSpectrum Matrix FiniteIdeles ClassSet
open scoped NumberField.AdeleRing
noncomputable section

variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {N : Norms (F := F) L} {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {p r : HeightOneSpectrum (𝓞 F)} (cp : IsCompact (U : Set L.H))
    {K : Type} [Field K] [CharZero K]

theorem inverse_translate (q : N.primes U p r) :
    ∃ z : L.H, (∀ a, Commute z a) ∧
      z * (operator cp q).element ∈
      DoubleCoset.doubleCoset (operator cp q).element⁻¹ U.toSubgroup U.toSubgroup := by
  let M := q.property.split.some
  let v := L.factor q.val
  let u := (Standard.exists_uniformizer q.val (F := F)).choose
  let c := GeneralLinearGroup.scalar (Fin 2) u⁻¹
  let w := interchange (q.val.adicCompletion F)
  have hw : v.incl (M.chart w) ∈ U :=
    q.property.full.incl _ ((M.integral _).mpr (integral_interchange _))
  refine ⟨v.incl (M.chart c),central_factor v _ ?_,
    DoubleCoset.mem_doubleCoset.mpr ⟨_,hw,_,hw,?_⟩⟩
  · intro a
    obtain ⟨b,rfl⟩ := M.chart.surjective a
    exact (central_scalar u⁻¹ b).map M.chart
  change v.incl (M.chart c) * v.incl (M.chart (SplitCoordinates.dilation u)) =
    v.incl (M.chart w) * (v.incl (M.chart (SplitCoordinates.dilation u)))⁻¹ *
      v.incl (M.chart w)
  rw [← map_mul, ← map_mul]
  unfold c
  rw [inverse_dilation]
  simp only [map_mul, map_inv, w]

theorem semisimple [Finite (Classes Γ U.toSubgroup)] (sq : SquareFactors Γ)
    (q : N.primes U p r) :
    Module.End.IsSemisimple (hecke K Γ U.toSubgroup (operator cp q).S) := by
  obtain ⟨_,hz,h⟩ := inverse_translate cp q
  exact (operator cp q).semisimple sq hz h

theorem span [IsAlgClosed K] [Finite (Classes Γ U.toSubgroup)] (sq : SquareFactors Γ) :
    Submodule.span K {f : Classes Γ U.toSubgroup → K | f ≠ 0 ∧ ∃ χ : N.primes U p r → K,
      ∀ q, hecke K Γ U.toSubgroup (operator cp q).S f = χ q • f} = ⊤ := by
  apply Weighted.span (fun q : N.primes U p r => hecke K Γ U.toSubgroup (operator cp q).S)
    _ (fun q => semisimple cp sq q)
  intro q t ne
  exact (operator cp q).commute (operator cp t) (L.disjoint (fun e => ne (Subtype.ext e)))

end
end ACSP.LocalGroups.Norms
