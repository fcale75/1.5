import ACSP.SubgroupTest
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Local groups and their restricted product -/
namespace ACSP
open Topology Filter RestrictedProduct Detection
noncomputable section

structure LocalGroups (ι : Type) where
  G : ι → Type
  [group : ∀ v, Group (G v)]
  [top : ∀ v, TopologicalSpace (G v)]
  [tg : ∀ v, IsTopologicalGroup (G v)]
  [haus : ∀ v, T2Space (G v)]
  [td : ∀ v, TotallyDisconnectedSpace (G v)]
  [sc : ∀ v, SigmaCompactSpace (G v)]
  K : ∀ v, OpenSubgroup (G v)
  [compact : ∀ v, CompactSpace (K v)]

attribute [instance] LocalGroups.group LocalGroups.top LocalGroups.tg LocalGroups.haus
  LocalGroups.td LocalGroups.sc LocalGroups.compact

namespace LocalGroups
variable {ι : Type} (L : LocalGroups ι)

abbrev H := RestrictedProduct L.G (fun v => (L.K v : Set (L.G v))) cofinite

instance op : Fact (∀ v, IsOpen (L.K v : Set (L.G v))) := ⟨fun v => (L.K v).isOpen⟩

instance disconnected : TotallyDisconnectedSpace L.H := by
  constructor
  exact isTotallyDisconnected_of_image (f := fun x : L.H => (x : ∀ v, L.G v))
    continuous_coe.continuousOn DFunLike.coe_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

open scoped Classical in
def factor (v : ι) : Factor (L.G v) L.H where
  incl := mulSingleMonoidHom L.K v
  proj := evalMonoidHom L.G (B := L.K) v
  left := mulSingle_eq_same L.K v
  apart g x h := by
    change x v = 1 at h
    apply RestrictedProduct.ext
    intro w
    change mulSingle L.K v g w * x w = x w * mulSingle L.K v g w
    by_cases e : w = v
    · subst w
      rw [h,mul_one,one_mul]
    rw [mulSingle_eq_of_ne L.K g e,mul_one,one_mul]

theorem disjoint {v w : ι} (ne : w ≠ v) (g : L.G v) :
    (L.factor w).proj ((L.factor v).incl g) = 1 := by
  classical
  exact mulSingle_eq_of_ne L.K g ne

theorem projection (v : ι) : Continuous (L.factor v).proj := continuous_eval v

theorem inclusion (v : ι) : Continuous (L.factor v).incl := by
  let S := ({v} : Set ι)ᶜ
  have big : cofinite ≤ 𝓟 S := le_principal_iff.mpr (Set.finite_singleton v).compl_mem_cofinite
  let f : L.G v → RestrictedProduct L.G (fun w => (L.K w : Set (L.G w))) (𝓟 S) :=
    fun g => RestrictedProduct.mk (fun w => (L.factor v).incl g w)
      (eventually_principal.mpr fun w hw => by
        change (L.factor w).proj ((L.factor v).incl g) ∈ _
        rw [L.disjoint (show w ≠ v from hw)]
        exact (L.K w).one_mem)
  have ct : Continuous f := by
    apply continuous_rng_of_principal_iff_forall.mpr
    intro w
    change Continuous (fun g => (L.factor w).proj ((L.factor v).incl g))
    by_cases e : w = v
    · subst w
      simp only [(L.factor v).left]
      exact continuous_id
    simp only [L.disjoint e]
    exact continuous_const
  exact (continuous_inclusion big).comp ct

end LocalGroups
end
end ACSP
