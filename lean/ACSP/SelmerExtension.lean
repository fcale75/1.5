import ACSP.OrderUnderExtension

/-! # Extension of square classes with even valuation away from S -/
namespace ACSP.SquareClasses
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum
open TwoLines.PrimeGenerator
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Pr" => HeightOneSpectrum (𝓞 L)

open QuadraticForms Filter
variable [Algebra F L] {S : Set (HeightOneSpectrum (𝓞 F))}

abbrev selmer (S : Set (HeightOneSpectrum (𝓞 F))) :=
  selmerGroup (S := S) (K := F) (n := 2)

def primesAbove (L : Type) [Field L] [Algebra F L] (S : Set (HeightOneSpectrum (𝓞 F))) :=
  {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 F) ∈ S}

def UnramifiedAway (L : Type) [Field L] [Algebra F L] (S : Set (HeightOneSpectrum (𝓞 F))) :=
  ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 F) ∉ S → w.asIdeal.ramificationIdx (𝓞 F) = 1

theorem finite_above (fin : S.Finite) : (primesAbove L S).Finite := by
  let f := (HeightOneSpectrum.under (𝓞 F) : Pr → Pl)
  have h (v : Pl) : {w | f w = v}.Finite := by
    have := Finite.of_injective _ (PrimeSeries.aboveEquiv (L := L) v).injective
    exact Set.finite_coe_iff.mp this
  exact (fin.biUnion fun v _ => h v).subset
    fun w hw => Set.mem_biUnion hw (show w ∈ {w' | f w' = f w} from rfl)

theorem enlarge (fin : S.Finite) :
    ∃ T : Set Pl, S ⊆ T ∧ T.Finite ∧ PrincipalAway T ∧ PrincipalAway (primesAbove L T) ∧
      UnramifiedAway L T := by
  obtain ⟨A,fa,pa⟩ := exists_principal_away (K := F)
  obtain ⟨B,fb,pb⟩ := exists_principal_away (K := L)
  let f := (HeightOneSpectrum.under (𝓞 F) : Pr → Pl)
  have fr := eventually_cofinite.mp (PrimeSeries.unramified_under F L)
  refine ⟨_,fun _ h => Or.inl h,fin.union (fa.union ((fb.image f).union fr)),
    pa.mono (fun _ h => Or.inr (Or.inl h)),pb.mono ?_,?_⟩
  · intro w hw
    exact Or.inr (Or.inr (Or.inl ⟨w,hw,rfl⟩))
  intro w hw
  by_contra bad
  exact hw (Or.inr (Or.inr (Or.inr (fun h => bad (h w rfl)))))

theorem selmer_extension (unr : UnramifiedAway L S) (x : Classes F) :
    fieldClasses (algebraMap F L) x ∈ selmer (primesAbove L S) ↔ x ∈ selmer S := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
  change squareClass L (Units.map (algebraMap F L).toMonoidHom a) ∈ selmer (primesAbove L S) ↔
    squareClass F a ∈ selmer S
  unfold selmer
  rw [selmer_mem,selmer_mem]
  constructor
  · intro h v hv
    obtain ⟨w,ew⟩ := above (L := L) v
    have out : w.under (𝓞 F) ∉ S := ew.symm ▸ hv
    change Even (ord v a)
    rw [← ord_under ew (unr w out)]
    exact h w out
  intro h w hw
  change Even (ord w _)
  rw [ord_under rfl (unr w hw)]
  exact h _ hw

end
end ACSP.SquareClasses

