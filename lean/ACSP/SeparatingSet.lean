import ACSP.SeparatingPrime

/-!
# The fixed set of prescribed places

A character trivial on the decomposition groups at D and on inertia
away from S and D is unramified outside S. Thus the list to be
separated is fixed before D is chosen. Reserve one more split
place t with new residue characteristic for the growing order.
-/
namespace ACSP.TwoLines
noncomputable section
variable {G Q : Type} [Group G] [TopologicalSpace G] {ε : Quadratic G}
    {frob : Q → G} {good : Set Q} {prime : Q → ℕ}
    {W : Q → Type} [∀ q, Group (W q)] {j : ∀ q, W q →* G}
    {S : Set Q} {I : Q → Subgroup G}

def outside (I : Q → Subgroup G) (S : Set Q) : Subgroup G := ⨆ q, ⨆ (_ : q ∉ S), I q

def quadraticList (I : Q → Subgroup G) (S : Set Q) : Set (Quadratic G) :=
  {χ | Function.Surjective χ ∧ IsLocallyConstant χ ∧ outside I S ≤ χ.ker}

omit [TopologicalSpace G] in
theorem old_list {χ : Quadratic G} {D : Set Q}
    (localInertia : ∀ q, I q ≤ (j q).range)
    (unram : outside I (S ∪ D) ≤ χ.ker)
    (split : ∀ q ∈ D, ∀ g, χ (j q g) = 1) : outside I S ≤ χ.ker := by
  apply iSup_le
  intro q
  apply iSup_le
  intro hq
  by_cases h : q ∈ D
  · intro g hg
    obtain ⟨x,rfl⟩ := localInertia q hg
    exact MonoidHom.mem_ker.mpr (split q h x)
  have n : q ∉ S ∪ D := fun e => e.elim hq h
  exact le_trans (le_iSup_of_le q (le_iSup (fun _ : q ∉ S ∪ D => I q) n)) unram

theorem DegreeOneDense.select (dense : DegreeOneDense frob good prime)
    (lc : IsLocallyConstant ε) (finite : (quadraticList I S).Finite)
    (bad : S.Finite) (admissible : Disjoint good S)
    (localInertia : ∀ q, I q ≤ (j q).range)
    (localFrob : ∀ q ∈ good, frob q ∈ (j q).range)
    (unram : ∀ q ∈ good, ε (frob q) = 1 → ∀ g, ε (j q g) = 1) :
    ∃ D : Set Q, D.Finite ∧ D ⊆ good ∧ Disjoint D S ∧
      (∀ q ∈ D, ∀ g, ε (j q g) = 1) ∧
      Separates ε (outside I (S ∪ D)) (fun q : D => j q.val) ∧
      ∃ t ∈ D, prime t ∉ prime '' S ∧ ∀ q ∈ D, q ≠ t → prime q ≠ prime t := by
  let L := {χ ∈ quadraticList I S | χ ≠ ε}
  have fin : L.Finite := finite.subset (fun _ h => h.1)
  let _ := fin.fintype
  choose q hq _ es cs using fun χ : L =>
    dense.distinguish lc χ.property.1.2.1 χ.property.1.1 χ.property.2 (bad.image prime)
  have small := Set.finite_range q
  obtain ⟨t,ht,nt,et,_⟩ := dense.at_element lc lc ((bad.union small).image prime) 1
  rw [map_one] at et
  let D := insert t (Set.range q)
  have sub : D ⊆ good := by
    rintro _ (rfl|⟨χ,rfl⟩)
    · exact ht
    exact hq _
  refine ⟨D,small.insert t,sub,admissible.mono_left sub,?_,?_,t,.inl rfl,?_,?_⟩
  · rintro _ (rfl|⟨χ,rfl⟩)
    · exact unram _ ht et
    exact unram _ (hq χ) (es χ)
  · intro χ onto sm away ne
    by_contra! all
    have prev := old_list localInertia away (fun a ha => all ⟨a,ha⟩)
    let c : L := ⟨χ,⟨onto,sm,prev⟩,ne⟩
    obtain ⟨w,hw⟩ := localFrob _ (hq c)
    exact cs c (hw ▸ all ⟨q c,.inr ⟨c,rfl⟩⟩ w)
  · exact fun h => nt (Set.image_mono Set.subset_union_left h)
  · rintro a (rfl|h) ne eq
    · exact ne rfl
    exact nt ⟨a,.inr h,eq⟩

end
end ACSP.TwoLines
