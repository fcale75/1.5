import ACSP.ImageDensity

/-!
# Omitting the level primes from the Hecke index set

The positive-density set is found before the level primes are
chosen. After deleting them the same denominator is retained,
and Frobenius compatibility is only required away from the level.
-/
namespace ACSP.Counting
open Filter
open scoped Classical
noncomputable section

variable {Q G : Type} [Group G] [TopologicalSpace G] {C : Counting Q}
    {frob : Q → G} {S A : Set Q}

def restrict (C : Counting Q) (A : Set Q) : Counting A where
  places n := (C.places n).subtype (· ∈ A)
  total := C.total
  grows := C.grows

theorem count_restrict (C : Counting Q) (n : ℕ) (A S : Set Q) :
    (C.restrict A).count n (Subtype.val ⁻¹' S) = C.count n (S ∩ A) := by
  have e : ((C.places n).subtype (· ∈ A)).filter (· ∈ (Subtype.val ⁻¹' S : Set A)) =
      ((C.places n).filter (· ∈ S)).subtype (· ∈ A) := by
    ext q
    simp
  unfold count restrict
  rw [e,Finset.card_subtype,Finset.filter_filter]
  congr 2
  ext q
  simp

theorem Positive.restrict (pos : C.Positive S) (fin : Aᶜ.Finite) :
    (C.restrict A).Positive (Subtype.val ⁻¹' S) := by
  obtain ⟨δ,hδ,hit⟩ := pos.cofinite fin
  refine ⟨δ,hδ,hit.mono fun n hn => ?_⟩
  rw [count_restrict]
  exact hn

theorem Chebotarev.restrict (ch : C.Chebotarev frob) (A : Set Q) :
    (C.restrict A).Chebotarev (fun q : A => frob q.val) := by
  intro H _ _ p onto lc B stable δ bd
  filter_upwards [ch p onto lc B stable δ bd] with n up
  let S := {q | p (frob q) ∈ B}
  change (C.restrict A).count n (Subtype.val ⁻¹' S) ≤ _
  rw [count_restrict]
  exact (C.mono n Set.inter_subset_left).trans up

theorem cofinite_restrict (A : Set Q) : Tendsto (fun q : A => q.val) cofinite cofinite := by
  intro B hb
  exact mem_cofinite.mpr ((mem_cofinite.mp hb).preimage Subtype.val_injective.injOn)

end
end ACSP.Counting
