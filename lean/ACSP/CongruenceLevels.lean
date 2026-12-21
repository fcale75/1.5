import ACSP.InvertedLevel

/-! # Triviality of the kernel implies the congruence subgroup property -/
namespace ACSP.Arithmetic
open Topology Set
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] (ρ : R →* G) (U : OpenSubgroup G)

theorem congruence_levels (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (ker : (p ρ U).ker = ⊥) (K : Subgroup (lattice ρ U)) (fin : K.FiniteIndex) :
    ∃ W : OpenSubgroup G, ∀ x : lattice ρ U, ρ x.val ∈ W → x ∈ K := by
  let N : FiniteIndexNormalSubgroup (lattice ρ U) := { toSubgroup := K.normalCore }
  obtain ⟨S,o,one,sub⟩ := lattice_detects ρ U N
  have op := (properties ρ U cp dense).2.1
  let T := (p ρ U) '' (Subtype.val '' S)
  have ot : IsOpen T := op _ ((level_open ρ U).isOpenMap_subtype_val _ o)
  have m : 1 ∈ T := ⟨1,⟨1,one,rfl⟩,map_one _⟩
  obtain ⟨W,w,le⟩ := Kernel.open_inside U.toSubgroup U.isOpen cp ot m
  refine ⟨⟨W,w⟩,fun x hx => ?_⟩
  obtain ⟨_,⟨y,hy,rfl⟩,e⟩ := le hx
  have inj := (MonoidHom.ker_eq_bot_iff (p ρ U)).mp ker
  have eq : y = atLattice ρ U x := Subtype.ext (inj e)
  exact K.normalCore_le (sub x (eq ▸ hy))

variable (H : Subgroup G) [H.Normal]

def awayLevel : OpenSubgroup (G ⧸ H) where
  toSubgroup := U.toSubgroup.map (QuotientGroup.mk' H)
  isOpen' := QuotientGroup.isOpenMap_coe _ U.isOpen

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem away_lattice : lattice ((QuotientGroup.mk' H).comp ρ) (awayLevel U H) =
    (U.toSubgroup ⊔ H).comap ρ := by
  change (U.toSubgroup.map (QuotientGroup.mk' H)).comap ((QuotientGroup.mk' H).comp ρ) = _
  rw [← Subgroup.comap_comap,Subgroup.comap_map_eq,QuotientGroup.ker_mk']

omit [T2Space G] in
theorem away_disconnected (cp : IsCompact (U : Set G)) [IsClosed (H : Set G)] :
    TotallyDisconnectedSpace (G ⧸ H) := by
  suffices TotallySeparatedSpace (G ⧸ H) by infer_instance
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y ne
  let q := QuotientGroup.mk' H
  have ct : Continuous q := QuotientGroup.continuous_mk
  have o : IsOpen (q ⁻¹' ({x⁻¹*y}ᶜ : Set (G ⧸ H))) := isOpen_compl_singleton.preimage ct
  have one : q 1 ≠ x⁻¹*y := by rw [map_one,ne_eq,eq_comm,inv_mul_eq_one]; exact ne
  obtain ⟨V,v,h⟩ := Kernel.open_inside U.toSubgroup U.isOpen cp o one
  have k : IsOpen (V.map q : Set (G ⧸ H)) := QuotientGroup.isOpenMap_coe _ v
  have cl : IsClopen (V.map q : Set (G ⧸ H)) := ⟨(V.map q).isClosed_of_isOpen k,k⟩
  refine ⟨_,cl.preimage (show Continuous (fun z => x⁻¹*z) from
    continuous_const.mul continuous_id),?_,?_⟩
  · change x⁻¹*x ∈ V.map q
    simp
  rintro ⟨g,hg,e⟩
  exact h hg e

omit [T2Space G] in
theorem inverted_of_trivial [IsClosed (H : Set G)] (cp : IsCompact (U : Set G))
    (dense : DenseRange ρ)
    (ker : (p ((QuotientGroup.mk' H).comp ρ) (awayLevel U H)).ker = ⊥) :
    InvertedCSP ρ H U := by
  have := away_disconnected U H cp
  let q := QuotientGroup.mk' H
  have ct : Continuous q := QuotientGroup.continuous_mk
  have d : DenseRange (q.comp ρ) := (QuotientGroup.mk'_surjective H).denseRange.comp dense ct
  have k : IsCompact (awayLevel U H : Set (G ⧸ H)) := cp.image ct
  unfold InvertedCSP
  rw [← away_lattice ρ U H]
  intro K fin
  obtain ⟨V,t⟩ := congruence_levels (q.comp ρ) (awayLevel U H) k d ker K fin
  let W : OpenSubgroup G := ⟨V.toSubgroup.comap q,V.isOpen.preimage ct⟩
  have le : H ≤ W.toSubgroup := by
    intro x hx
    change q x ∈ V
    rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact V.one_mem
  exact ⟨W,fun x hx => t x (by rw [sup_eq_left.mpr le] at hx; exact hx)⟩

end
end ACSP.Arithmetic
