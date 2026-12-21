import ACSP.AdelicGroups
import ACSP.IntegralAdeles

/-!
# A countable compact covering of the finite adelic group

In the nth set allow a compact enlargement of the integral groups
at primes of norm at most n. Each adele has only finitely many
nonintegral components, so these sets exhaust the group.
-/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Topology Filter RestrictedProduct
noncomputable section

theorem compact_box {ι : Type} (L : LocalGroups ι) (B : ∀ v, Set (L.G v))
    (cp : ∀ v, IsCompact (B v)) (int : ∀ᶠ v in cofinite, B v ⊆ L.K v) :
    IsCompact {x : L.H | ∀ v, x v ∈ B v} := by
  let S := {v | B v ⊆ L.K v}
  have big : cofinite ≤ 𝓟 S := le_principal_iff.mpr int
  let _ : ∀ v, CompactSpace (B v) := fun v => isCompact_iff_compactSpace.mp (cp v)
  let f : (∀ v, B v) → RestrictedProduct L.G (fun v => (L.K v : Set (L.G v))) (𝓟 S) :=
    fun x => RestrictedProduct.mk (fun v => (x v).val)
      (eventually_principal.mpr fun v hv => (show B v ⊆ L.K v from hv) (x v).property)
  have c : Continuous f := continuous_rng_of_principal_iff_forall.mpr fun v =>
    continuous_subtype_val.comp (continuous_apply v)
  have h := isCompact_range ((continuous_inclusion big).comp c)
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨fun v => ⟨_,hx v⟩,rfl⟩
  rintro ⟨y,rfl⟩
  exact fun v => (y v).property

variable {F : Type} [Field F] [NumberField F] (L : LocalGroups (HeightOneSpectrum (𝓞 F)))
local notation "Pl" => HeightOneSpectrum (𝓞 F)

instance sigma : SigmaCompactSpace L.H := by
  classical
  let B (n : ℕ) (v : Pl) : Set (L.G v) :=
    if v.asIdeal.absNorm ≤ n then (L.K v : Set (L.G v)) ∪ compactCovering (L.G v) n else L.K v
  refine ⟨fun n => {x | ∀ v, x v ∈ B n v},fun n => L.compact_box (B n) ?_ ?_,?_⟩
  · intro v
    have c : IsCompact (L.K v : Set (L.G v)) := isCompact_iff_compactSpace.mpr (L.compact v)
    unfold B
    split
    · exact c.union (isCompact_compactCovering _ _)
    exact c
  · have fin : {v : Pl | v.asIdeal.absNorm ≤ n}.Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n
    filter_upwards [fin.compl_mem_cofinite] with v hv
    unfold B
    simp only [show ¬ v.asIdeal.absNorm ≤ n from hv, ↓reduceIte, Set.Subset.rfl]
  apply Set.eq_univ_of_forall
  intro x
  choose m hm using fun v => Set.mem_iUnion.mp
    (show x v ∈ ⋃ n, compactCovering (L.G v) n by rw [iUnion_compactCovering]; trivial)
  have fin := eventually_cofinite.mp x.eventually
  obtain ⟨n,large⟩ := (fin.image (fun v => max (m v) v.asIdeal.absNorm)).exists_le
  refine Set.mem_iUnion.mpr ⟨n,fun v => ?_⟩
  by_cases h : x v ∈ L.K v
  · unfold B
    split
    · exact Or.inl h
    exact h
  obtain ⟨a,b⟩ := max_le_iff.mp (large _ ⟨v,h,rfl⟩)
  unfold B
  simp only [b, ↓reduceIte]
  exact Or.inr (compactCovering_subset _ a (hm v))

end
end ACSP.LocalGroups
