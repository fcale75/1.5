import ACSP.IntegralSign
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# Choosing a uniform period on definite classes

Compact representatives give one open right stabilizer. An open
subgroup of the adelic group cuts out a subgroup of finite index
in a compact group of central units, giving one exponent that
works for all rational units.
-/
namespace ACSP.ClassSet
open Topology Filter
noncomputable section
variable {T A k : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Field k]

def CompactClasses (Δ : Subgroup T) : Prop :=
  ∃ K : Set T, IsCompact K ∧ ∀ x : T, ∃ δ ∈ Δ, ∃ y ∈ K, x = δ*y

def periods (b : T → k) : Subgroup T where
  carrier := {g | ∀ x, b (x*g) = b x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    rw [← mul_assoc,hh,hg]
  inv_mem' := by
    intro g hg x
    simpa using (hg (x*g⁻¹)).symm

theorem CompactClasses.open_periods {Δ : Subgroup T} (compact : CompactClasses Δ)
    {b : T → k} (lc : IsLocallyConstant b) (rat : ∀ δ ∈ Δ, ∀ t, b (δ*t) = b t) :
    IsOpen (periods b : Set T) := by
  obtain ⟨K,hK,cover⟩ := compact
  have l : IsLocallyConstant (fun p : T × T => b (p.1*p.2) - b p.1) :=
    (lc.comp_continuous (continuous_fst.mul continuous_snd)).sub
      (lc.comp_continuous continuous_fst)
  have sub : K ×ˢ ({1} : Set T) ⊆ {p : T × T | b (p.1*p.2) - b p.1 = 0} := by
    rintro ⟨y,g⟩ ⟨_,hg⟩
    change g = 1 at hg
    simp [hg]
  obtain ⟨V,U,_,op,v,u,q⟩ := generalized_tube_lemma hK isCompact_singleton (l.isOpen_fiber 0) sub
  apply (periods b).isOpen_of_mem_nhds (g := 1)
  apply mem_of_superset (op.mem_nhds (u rfl))
  intro g hg x
  obtain ⟨δ,hδ,y,hy,rfl⟩ := cover x
  rw [mul_assoc,rat δ hδ,rat δ hδ]
  exact sub_eq_zero.mp (q (show (y,g) ∈ V ×ˢ U from ⟨v hy,hg⟩))

theorem scalar_exponent (K : Subgroup A) [CompactSpace K] (central : K ≤ Subgroup.center A)
    (V : OpenSubgroup A) : ∃ n : ℕ, n ≠ 0 ∧ ∀ z ∈ K, z^n ∈ V := by
  let W := V.toSubgroup.comap K.subtype
  have normal : W.Normal := by
    constructor
    intro x hx y
    have comm : y*x = x*y :=
      Subtype.ext ((Subgroup.mem_center_iff.mp (central x.property)) y.val)
    rwa [comm,mul_inv_cancel_right]
  let L : OpenNormalSubgroup K :=
    { toSubgroup := W
      isOpen' := V.isOpen.preimage continuous_subtype_val
      isNormal' := normal }
  have : W.FiniteIndex := L.toFiniteIndexNormalSubgroup.isFiniteIndex'
  exact ⟨W.index,Subgroup.FiniteIndex.index_ne_zero,fun z hz => W.pow_index_mem ⟨z,hz⟩⟩

end
end ACSP.ClassSet
