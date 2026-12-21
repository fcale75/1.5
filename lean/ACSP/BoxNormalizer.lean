import ACSP.BoxShrink

/-! # Inclusions and normalizers for a product level -/
namespace ACSP.LocalGroups.Box
noncomputable section
variable {ι : Type} {L : LocalGroups ι} (X : L.Box) {v : ι}

theorem incl_mem (g : L.G v) : (L.factor v).incl g ∈ X.level ↔ g ∈ X.U v := by
  constructor
  · intro h
    have e : (L.factor v).proj ((L.factor v).incl g) ∈ X.U v := h v
    rwa [(L.factor v).left] at e
  intro h w
  change (L.factor w).proj ((L.factor v).incl g) ∈ X.U w
  by_cases e : w = v
  · subst w
    rwa [(L.factor v).left]
  rw [L.disjoint e]
  exact (X.U w).one_mem

theorem incl_normalizes (g : L.G v)
    (n : g ∈ Subgroup.normalizer ((X.U v).toSubgroup : Set (L.G v))) :
    (L.factor v).incl g ∈ Subgroup.normalizer (X.level.toSubgroup : Set L.H) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  apply forall_congr'
  intro w
  let p := (L.factor w).proj
  change p y ∈ X.U w ↔ p ((L.factor v).incl g * y * ((L.factor v).incl g)⁻¹) ∈ X.U w
  rw [map_mul,map_mul,map_inv]
  unfold p
  by_cases e : w = v
  · subst w
    rw [(L.factor v).left]
    exact Subgroup.mem_normalizer_iff.mp n _
  rw [L.disjoint e,inv_one,one_mul,mul_one]

end
end ACSP.LocalGroups.Box
