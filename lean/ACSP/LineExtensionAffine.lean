import ACSP.LineExtensionGlue

/-! # A section of a line bundle on an affine open generating at a prescribed point -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} {L : X.Modules} {U V W B : X.Opens}

set_option maxHeartbeats 800000

namespace LineExtension
open LocalFrameMap

variable [AlgebraicGeometry.IsIntegral X]

theorem extend (free : locallyFreeOne L) (compact : IsCompact (U : Set X))
    (f : Γ(X,U)) (ne : ((X.basicOpen f) : Set X).Nonempty) (x : Γ(L,X.basicOpen f)) :
    ∃ (n : ℕ) (t : Γ(L,U)), LocalFrameMap.res L (X.basicOpen_le f) t = multiple f x n := by
  classical
  choose v le data mem using fun i : U => affine_frame free U i.val i.property
  choose n hn using fun i : U => local_multiple f x (le i) (data i).1 (data i).2.choose_spec
  obtain ⟨J,hJ⟩ := compact.elim_finite_subcover (fun i => (v i : Set X))
    (fun i => (v i).isOpen) (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,mem ⟨y,hy⟩⟩)
  have cov : U ≤ ⨆ i : J, v i.val := by
    intro y hy
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hJ hy)
    exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,h⟩
  let m := J.sup n
  choose t ht using fun i : J => hn i.val m (Finset.le_sup (f := n) i.property)
  exact ⟨m,glue (fun i : J => v i.val) (fun i => le i.val) cov
    (fun i => (data i.val).2) (X.basicOpen_le f) ne (multiple f x m) t ht⟩

theorem generate (free : locallyFreeOne L) (aff : IsAffineOpen U) (y : X) (hy : y ∈ U) :
    ∃ t : Γ(L,U), GeneratesNear L y t := by
  obtain ⟨V,hv,e,he⟩ := free y
  obtain ⟨f,hf,mem⟩ := aff.exists_basicOpen_le (V := V) ⟨y,hv⟩ hy
  obtain ⟨n,t,ht⟩ := extend free aff.isCompact f ⟨y,mem⟩ (LocalFrameMap.res L hf e)
  refine ⟨t,X.basicOpen f,X.basicOpen_le f,mem,?_⟩
  intro W b
  unfold LocalFrameMap.res multiple at ht
  rw [← SectionProduct.restrict_twice L (X.basicOpen_le f) b t,ht,L.map_smul,
    SectionProduct.restrict_twice,map_pow,← Functor.map_comp_apply]
  exact TensorFrame.scale_unit (he W (b.trans hf)) ((unit_on_smaller f b).pow n)

end LineExtension

end
end ACSP.Inversion.ProjectivePair.Cech

