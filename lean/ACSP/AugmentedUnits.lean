import ACSP.HerbrandRank
import ACSP.SUnitCohomology

/-! # Adding a trivial integral summand to the S-units

The valuations at the finite places of S, together with the extra
coordinate, have kernel the ordinary units. Thus it suffices to
construct one independent element per finite or infinite place.
-/
namespace ACSP.SquareClasses
noncomputable section
open NumberField IsDedekindDomain Herbrand Module
open scoped Classical
local notation "Z" => Multiplicative ℤ
variable {L : Type} [Field L] [NumberField L]
local notation "Pl" => HeightOneSpectrum (𝓞 L)
variable (T : Set (HeightOneSpectrum (𝓞 L)))

abbrev Augmented (T : Set (HeightOneSpectrum (𝓞 L))) := sUnits T × Multiplicative ℤ

def coordinates : Augmented T →* (Option T → Z) :=
  MonoidHom.pi fun i => match i with
    | none => MonoidHom.snd _ _
    | some w => w.val.valuationOfNeZero.comp ((sUnits T).subtype.comp (MonoidHom.fst _ _))

def fromUnit : (𝓞 L)ˣ →* Augmented T where
  toFun u := (⟨(emptyUnits u).val,fun w _ => (emptyUnits u).property w (Set.notMem_empty _)⟩,1)
  map_one' := Prod.ext (Subtype.ext (congrArg (fun a : sUnits (K := L) ∅ => a.val) (map_one (emptyUnits (K := L))))) rfl
  map_mul' a b := Prod.ext (Subtype.ext (congrArg (fun a : sUnits (K := L) ∅ => a.val) (map_mul emptyUnits a b)))
    (one_mul _).symm

theorem coordinates_kernel : (coordinates T).ker = (fromUnit T).range := by
  ext x
  constructor
  · intro hx
    have h := MonoidHom.mem_ker.mp hx
    have unit : x.1.val ∈ sUnits (K := L) ∅ := by
      intro w _
      by_cases hw : w ∈ T
      · exact congrFun h (some ⟨w,hw⟩)
      exact x.1.property w hw
    obtain ⟨u,hu⟩ := emptyUnits.surjective ⟨x.1.val,unit⟩
    exact ⟨u,Prod.ext (Subtype.ext (congrArg (fun a : sUnits (K := L) ∅ => a.val) hu)) (congrFun h none).symm⟩
  rintro ⟨u,rfl⟩
  apply MonoidHom.mem_ker.mpr
  funext i
  cases i with
  | none => rfl
  | some w => exact (emptyUnits u).property w.val (Set.notMem_empty _)

theorem augmented_rank [Fintype T] :
    finrank ℤ (Additive (Augmented T)) ≤ Fintype.card (InfinitePlace L ⊕ T) := by
  have := sUnits_fg (Set.finite_coe_iff.mp (inferInstance : Finite T))
  apply (rank_bound (coordinates T)).trans
  rw [coordinates_kernel,Fintype.card_option,Fintype.card_sum]
  have h : finrank ℤ (Additive (fromUnit T).range) ≤ finrank ℤ (Additive (𝓞 L)ˣ) :=
    LinearMap.finrank_le_finrank_of_surjective
      (f := (MonoidHom.toAdditive (fromUnit T).rangeRestrict).toIntLinearMap)
      (fromUnit T).rangeRestrict_surjective
  rw [NumberField.Units.finrank_eq,NumberField.Units.rank] at h
  have := Fintype.card_pos (α := InfinitePlace L)
  omega

theorem augmented_index [Fintype T] (v : InfinitePlace L ⊕ T → Augmented T)
    (inj : Function.Injective (evaluate v)) : (evaluate v).range.FiniteIndex := by
  have := sUnits_fg (Set.finite_coe_iff.mp (inferInstance : Finite T))
  exact full_rank _ inj (augmented_rank T)

end
end ACSP.SquareClasses
