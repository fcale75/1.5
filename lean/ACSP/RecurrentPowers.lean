import ACSP.AdelicCompact

/-!
# Recurrence in a restricted product

An element whose positive powers stay in a compact set at each place
has positive powers arbitrarily close to one. Only finitely many places
need a compact set larger than the fixed integral subgroup.
-/
namespace ACSP.Arithmetic
open Topology Filter
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def InCompact (u : ℕ → X) := ∃ C : Set X, IsCompact C ∧ ∀ n, u n ∈ C

namespace InCompact
variable {u v : ℕ → X}

theorem constant (x : X) : InCompact (fun _ => x) :=
  ⟨_,isCompact_singleton,fun _ => Set.mem_singleton x⟩

theorem add [Add X] [ContinuousAdd X] (a : InCompact u) (b : InCompact v) :
    InCompact (fun n => u n + v n) := by
  obtain ⟨A,c,h⟩ := a
  obtain ⟨B,d,k⟩ := b
  exact ⟨_,c.add d,fun n => ⟨_,h n,_,k n,rfl⟩⟩

theorem mul [Mul X] [ContinuousMul X] (a : InCompact u) (b : InCompact v) :
    InCompact (fun n => u n * v n) := by
  obtain ⟨A,c,h⟩ := a
  obtain ⟨B,d,k⟩ := b
  exact ⟨_,c.mul d,fun n => ⟨_,h n,_,k n,rfl⟩⟩

theorem image (a : InCompact u) {f : X → Y} (ct : Continuous f) :
    InCompact (fun n => f (u n)) := by
  obtain ⟨A,c,h⟩ := a
  exact ⟨_,c.image ct,fun n => ⟨_,h n,rfl⟩⟩

theorem of_closed {f : X → Y} (emb : IsClosedEmbedding f) (a : InCompact (fun n => f (u n))) :
    InCompact u := by
  obtain ⟨A,c,h⟩ := a
  exact ⟨_,emb.isCompact_preimage c,h⟩

theorem pi {I : Type} {g : ℕ → I → X} (a : ∀ i, InCompact (fun n => g n i)) :
    InCompact g := by
  choose C c h using a
  exact ⟨_,isCompact_univ_pi c,fun n i _ => h i n⟩

theorem restricted {ι : Type} {L : LocalGroups ι} (g : L.H)
    (small : ∀ v, InCompact (fun n : ℕ => g v ^ n)) : InCompact (fun n : ℕ => g^n) := by
  classical
  choose B c h using small
  let C (v : ι) := if g v ∈ L.K v then (L.K v : Set (L.G v)) else B v
  have cp (v) : IsCompact (C v) := by
    unfold C
    split
    · exact isCompact_iff_compactSpace.mpr (L.compact v)
    exact c v
  have int : ∀ᶠ v in cofinite, C v ⊆ L.K v := by
    filter_upwards [g.eventually] with v hv
    change g v ∈ L.K v at hv
    simp [C,hv]
  refine ⟨_,L.compact_box C cp int,fun n v => ?_⟩
  change (L.factor v).proj (g ^ n) ∈ C v
  rw [map_pow]
  unfold C
  split
  · exact (L.K v).pow_mem (by assumption) n
  exact h v n

theorem recurrent [Group X] [IsTopologicalGroup X] {g : X}
    (small : InCompact (fun n : ℕ => g ^ n)) {W : Set X} (near : W ∈ 𝓝 (1 : X)) :
    ∃ n : ℕ, 0 < n ∧ g ^ n ∈ W := by
  obtain ⟨C,c,h⟩ := small
  have hit : map (fun n : ℕ => g ^ n) atTop ≤ 𝓟 C :=
    le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall h))
  obtain ⟨x,_,hx⟩ := c.exists_mapClusterPt hit
  have ct : Continuous (fun p : X × X => p.1 * p.2⁻¹) := continuous_fst.mul continuous_snd.inv
  have hn : {p : X × X | p.1 * p.2⁻¹ ∈ W} ∈ 𝓝 (x,x) :=
    ct.continuousAt (by simpa using near)
  obtain ⟨A,a,B,b,sub⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨m,hm⟩ := (hx.frequently b).exists
  obtain ⟨n,hn,ha⟩ := frequently_atTop.mp (hx.frequently a) (m+1)
  refine ⟨n-m,by omega,?_⟩
  rw [pow_sub g (show m ≤ n by omega)]
  exact sub (show (g^n,g^m) ∈ _ from ⟨ha,hm⟩)

end InCompact
end
end ACSP.Arithmetic
