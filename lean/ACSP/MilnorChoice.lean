import ACSP.MilnorOpenCell
import Mathlib.Topology.Separation.Profinite

/-! # Locally constant choices of translates, respecting a compact open subgroup -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]
open Filter Topology TopologicalSpace
variable {X Y : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X] [Nonempty X]

theorem choose_local (P : X → Y → Prop) (op : ∀ y, IsOpen {x | P x y})
    (hit : ∀ x, ∃ y, P x y) : ∃ u : X → Y, IsLocallyConstant u ∧ ∀ x, P x (u x) := by
  classical
  choose a ha using hit
  have basis : IsTopologicalBasis {s : Set X | IsClopen s} := loc_compact_Haus_tot_disc_of_zero_dim
  choose V hv mem sub using fun x => basis.mem_nhds_iff.mp ((op (a x)).mem_nhds (ha x))
  have cl : ∀ x, IsClopen (V x) := hv
  obtain ⟨T,count,e⟩ := isOpen_iUnion_countable V (fun x => (cl x).2)
  have cover (x : X) : ∃ y ∈ T, x ∈ V y := by
    have m : x ∈ ⋃ i ∈ T, V i := by rw [e]; exact Set.mem_iUnion.mpr ⟨x,mem x⟩
    simpa only [Set.mem_iUnion,exists_prop] using m
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y,hy,_⟩ := cover x₀
  obtain ⟨f,rfl⟩ := count.exists_eq_range ⟨y,hy⟩
  have ex (x : X) : ∃ n, x ∈ V (f n) := by
    obtain ⟨_,⟨n,rfl⟩,h⟩ := cover x
    exact ⟨n,h⟩
  let j := fun x => Nat.find (ex x)
  refine ⟨fun x => a (f (j x)),?_,fun x => sub _ (Nat.find_spec (ex x))⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have good : ∀ᶠ z in 𝓝 x, ∀ n ∈ Finset.range (j x), z ∉ V (f n) := by
    apply (Finset.eventually_all _).mpr
    intro n h
    exact (cl _).1.isOpen_compl.mem_nhds (Nat.find_min (ex x) (Finset.mem_range.mp h))
  filter_upwards [good,(cl (f (j x))).2.mem_nhds (Nat.find_spec (ex x))] with z hz hz'
  have same : j z = j x := (Nat.find_eq_iff (ex z)).mpr
    ⟨hz',fun n h => hz n (Finset.mem_range.mpr h)⟩
  rw [same]

variable {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [LocallyCompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] [SecondCountableTopology R]

theorem choose_translate {U : Set R} (op : IsOpen U) (many : SixTranslates U ⊤)
    (S : OpenSubgroup R) {V : Set R} (vo : IsOpen V) (sub : V ⊆ U)
    (plenty : SixTranslates V S.toSubgroup) :
    ∃ u : R → R, Continuous u ∧ (∀ g, u g ∈ U ∧ g*u g ∈ U) ∧
      ∀ g ∈ S, u g ∈ V ∧ g*u g ∈ V := by
  let P := fun g y => (y ∈ U ∧ g*y ∈ U) ∧ (g ∈ S → y ∈ V ∧ g*y ∈ V)
  have opened (y : R) : IsOpen {g | P g y} := by
    have ct : Continuous (fun g : R => g*y) := continuous_id.mul continuous_const
    simp only [P,imp_iff_not_or,Set.ofPred_and,Set.ofPred_or]
    exact (isOpen_const.inter (op.preimage ct)).inter
      (S.isClosed.isOpen_compl.union (isOpen_const.inter (vo.preimage ct)))
  have hit (g : R) : ∃ y, P g y := by
    by_cases h : g ∈ S
    · obtain ⟨y,e,f⟩ := plenty.pair g h
      exact ⟨y,⟨sub e,sub f⟩,fun _ => ⟨e,f⟩⟩
    obtain ⟨y,e,f⟩ := many.pair g trivial
    exact ⟨y,⟨e,f⟩,fun k => (h k).elim⟩
  obtain ⟨u,cu,hu⟩ := choose_local P opened hit
  exact ⟨u,cu.continuous,fun g => (hu g).1,fun g => (hu g).2⟩

end
end ACSP.Milnor
