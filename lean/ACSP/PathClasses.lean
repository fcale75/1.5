import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Subpath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Propagating a choice of path classes from local to global -/
namespace ACSP.TwoCharts
open Set Topology Filter Path.Homotopic
noncomputable section
variable {X : Type} [TopologicalSpace X] {o x y : X}
local notation "Q" => Path.Homotopic.Quotient

theorem small_segment (p : Path x y) (s : unitInterval) {U : Set X} (op : IsOpen U)
    (hs : p s ∈ U) : ∀ᶠ t in 𝓝 s, ∀ z, p.subpath s t z ∈ U := by
  have ct : Continuous (fun u : unitInterval × unitInterval => p.subpath s u.1 u.2) :=
    p.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
  have sub : {s} ×ˢ (univ : Set unitInterval) ⊆
      (fun u : unitInterval × unitInterval => p.subpath s u.1 u.2) ⁻¹' U := by
    rintro ⟨t,z⟩ ⟨(rfl : t = s),_⟩
    change p.subpath t t z ∈ U
    simpa using hs
  obtain ⟨V,W,ov,_,hv,all,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (op.preimage ct) sub
  filter_upwards [ov.mem_nhds (hv rfl)] with t ht z
  exact @h (t,z) ⟨ht,all (mem_univ z)⟩

theorem remove_cast (f : ∀ a : X, Q o a) (p : Path x y)
    {u v : X} (hx : u = x) (hy : v = y)
    (h : (f u).trans (.mk (p.cast hx hy)) = f v) :
    (f x).trans (.mk p) = f y := by
  subst u v
  exact h

theorem path_class (f : ∀ a : X, Q o a)
    (localRule : ∀ a, ∃ U : Set X, IsOpen U ∧ a ∈ U ∧
      ∀ b (q : Path a b), (∀ t, q t ∈ U) → (f a).trans (.mk q) = f b)
    (p : Path x y) : (f x).trans (.mk p) = f y := by
  let g := fun t => (f (p t)).trans (.mk (p.subpath t 1))
  have lc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    obtain ⟨U,op,hs,e⟩ := localRule (p s)
    filter_upwards [small_segment p s op hs] with t ht
    unfold g
    rw [← e _ _ ht,Quotient.trans_assoc,mk_subpath_trans_mk_subpath]
  have h := lc.apply_eq_of_preconnectedSpace 0 1
  unfold g at h
  rw [Path.subpath_zero_one,Path.subpath_self,Quotient.mk_refl,Quotient.trans_refl] at h
  exact remove_cast f p p.source p.target h

end
end ACSP.TwoCharts
