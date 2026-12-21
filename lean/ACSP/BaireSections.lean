import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.Lemmas

/-!
# Borel dependence of a category quantifier

For a Borel set in a product, the parameters whose sections are
nonmeagre in a fixed open subset form a Borel set. The complement
step uses a countable base for the second factor.
-/
namespace ACSP.Category
open Topology Filter Set TopologicalSpace
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem meet_open [BaireSpace X] {V : Set X} (op : IsOpen V) (ne : V.Nonempty)
    {P : X → Prop} (h : ∀ᶠ x in residual X, P x) : ∃ x ∈ V, P x :=
  (dense_of_mem_residual (show {x | P x} ∈ residual X from h)).inter_open_nonempty V op ne

theorem large_open {A V : Set Y} (hA : BaireMeasurableSet A) (o : IsOpen V)
    (big : ¬ IsMeagre (V ∩ A)) :
    ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∧ ∀ᶠ y in residual Y, y ∈ U → y ∈ A := by
  obtain ⟨W,w,e⟩ := hA.residualEq_isOpen
  refine ⟨V ∩ W,o.inter w,?_,inter_subset_left,?_⟩
  · by_contra n
    apply big
    change ∀ᶠ y in residual Y, y ∉ V ∩ A
    filter_upwards [e.mem_iff] with y hy h
    exact n ⟨y,h.1,hy.mp h.2⟩
  filter_upwards [e.mem_iff] with y hy h
  exact hy.mpr h.2

def many (A : Set (X × Y)) (V : Set Y) : Set X :=
  {x | ¬ IsMeagre (V ∩ {y | (x,y) ∈ A})}

variable [BaireSpace Y]

omit [TopologicalSpace X] in
theorem many_compl {A : Set (X × Y)} (sec : ∀ x, BaireMeasurableSet {y | (x,y) ∈ Aᶜ})
    {V : Set Y} (op : IsOpen V) {B : Set (Set Y)} (basis : IsTopologicalBasis B)
    (ne : ∅ ∉ B) :
    many Aᶜ V = ⋃ W ∈ {W ∈ B | W ⊆ V}, (many A W)ᶜ := by
  ext x
  simp only [mem_iUnion,mem_ofPred_eq,mem_compl_iff]
  constructor
  · intro h
    obtain ⟨U,o,⟨y,hy⟩,sub,k⟩ := large_open (sec x) op h
    obtain ⟨W,m,_,s⟩ := basis.exists_subset_of_mem_open hy o
    refine ⟨W,⟨m,s.trans sub⟩,fun hn => hn ?_⟩
    change ∀ᶠ z in residual Y, z ∉ W ∩ {z | (x,z) ∈ A}
    filter_upwards [k] with z hz a
    exact hz (s a.1) a.2
  rintro ⟨W,⟨m,s⟩,hn⟩ h
  have w : W.Nonempty := nonempty_iff_ne_empty.mpr (fun e => ne (e ▸ m))
  have l : IsMeagre (W ∩ {y | (x,y) ∈ A}) := not_not.mp hn
  apply not_isMeagre_of_isOpen (basis.isOpen m) w
  refine IsMeagre.mono ?_ (l.union h)
  intro y hy
  by_cases a : (x,y) ∈ A
  · exact Or.inl ⟨hy,a⟩
  exact Or.inr ⟨s hy,a⟩

variable [SecondCountableTopology Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [BorelSpace (X × Y)]

theorem many_borel {A : Set (X × Y)} (m : MeasurableSet A) :
    ∀ V : Set Y, IsOpen V → MeasurableSet (many A V) := by
  induction A, m using MeasurableSet.induction_on_open with
  | isOpen A o =>
    intro V op
    have eq : many A V = Prod.fst '' (A ∩ Prod.snd ⁻¹' V) := by
      ext x
      have h : IsOpen (V ∩ {y | (x,y) ∈ A}) := op.inter
        (o.preimage (continuous_const.prodMk continuous_id))
      constructor
      · intro big
        have ne : (V ∩ {y | (x,y) ∈ A}).Nonempty := by
          by_contra n
          exact big (show IsMeagre (V ∩ {y | (x,y) ∈ A}) from
            Eventually.of_forall fun y hy => n ⟨y,hy⟩)
        obtain ⟨y,yv,ya⟩ := ne
        exact ⟨(x,y),⟨ya,yv⟩,rfl⟩
      rintro ⟨⟨x,y⟩,⟨a,v⟩,rfl⟩
      exact not_isMeagre_of_isOpen h ⟨y,v,a⟩
    rw [eq]
    exact (isOpenMap_fst _ (o.inter (op.preimage continuous_snd))).measurableSet
  | compl A m ih =>
    intro V op
    obtain ⟨B,c,n,b⟩ := exists_countable_basis Y
    have sec (x : X) : BaireMeasurableSet {y | (x,y) ∈ Aᶜ} :=
      (m.compl.preimage (measurable_const.prodMk measurable_id)).baireMeasurableSet
    rw [many_compl sec op b n]
    exact MeasurableSet.biUnion (c.mono (sep_subset _ _))
      fun W h => (ih W (b.isOpen h.1)).compl
  | iUnion a _ _ ih =>
    intro V op
    have eq : many (⋃ i, a i) V = ⋃ i, many (a i) V := by
      ext x
      rw [mem_iUnion]
      constructor
      · intro h
        by_contra! n
        apply h
        have e : {y | (x,y) ∈ ⋃ i, a i} = ⋃ i, {y | (x,y) ∈ a i} := by ext; simp
        rw [e,inter_iUnion]
        exact isMeagre_iUnion (fun i => not_not.mp (n i))
      rintro ⟨i,h⟩ k
      apply h
      refine IsMeagre.mono ?_ k
      intro y hy
      exact ⟨hy.1,mem_iUnion.mpr ⟨i,hy.2⟩⟩
    rw [eq]
    exact MeasurableSet.iUnion fun i => ih i V op

end ACSP.Category
