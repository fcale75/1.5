import ACSP.EvaluationFactor

/-!
# The rational subgroup for a single odd place

Project away the local component to describe the subgroup where
all other odd components are integral and the component at two
belongs to the smaller level. Strong approximation gives density
in the omitted factor. Enlarging the level by the reflection adds
at most one coset.
-/
namespace ACSP.Theta
noncomputable section
variable {R G H : Type} [Group R] [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
    {U : OpenSubgroup G} {π : G →* H} {ι : H →* G} {ρ : R →* G} {r : R}

structure Level (ρ : R →* G) (U : OpenSubgroup G) (π : G →* H) (ι : H →* G)
    (r : R) where
  small : OpenSubgroup G
  le : small ≤ U
  reflection : ρ r ∈ U
  cosets : ∀ g ∈ U, g ∈ small ∨ (ρ r)⁻¹ * g ∈ small
  cont : Continuous π
  ct : Continuous ι
  right : ∀ h, π (ι h) = h
  commute : ∀ h g, π g = 1 → Commute (ι h) g
  integral : ∀ g ∈ U, ι (π g) ∈ small

namespace Level
variable (B : Level ρ U π ι r)

def away : G →* G where
  toFun g := (ι (π g))⁻¹ * g
  map_one' := by simp
  map_mul' g t := by
    have c := (B.commute (π t) ((ι (π g))⁻¹ * g)
      (by rw [map_mul,map_inv,B.right,inv_mul_cancel])).inv_left
    rw [map_mul,map_mul,mul_inv_rev,mul_assoc,← mul_assoc (ι (π g))⁻¹,
      ← mul_assoc,c.eq,mul_assoc]

omit [IsTopologicalGroup G] in
theorem decompose (g : G) : ι (π g) * B.away g = g := mul_inv_cancel_left _ _

omit [IsTopologicalGroup G] in
theorem omit_place (h : H) : B.away (ι h) = 1 := by
  change (ι (π (ι h)))⁻¹ * ι h = 1
  rw [B.right,inv_mul_cancel]

def group : Subgroup R := B.small.toSubgroup.comap (B.away.comp ρ)

def localMap : B.group →* H := (π.comp ρ).comp B.group.subtype

theorem dense (strong : DenseRange ρ) : DenseRange B.localMap := by
  intro x
  apply mem_closure_iff.mpr
  intro V op hx
  have c : Continuous B.away :=
    (B.ct.comp B.cont).inv.mul continuous_id
  obtain ⟨a,ha,ha'⟩ := strong.exists_mem_open
    ((op.preimage B.cont).inter (B.small.isOpen.preimage c))
    ⟨ι x,show π (ι x) ∈ V by rw [B.right]; exact hx,
      show B.away (ι x) ∈ B.small by rw [B.omit_place]; exact B.small.one_mem⟩
  exact ⟨_,ha,⟨a,ha'⟩,rfl⟩

omit [IsTopologicalGroup G] in
theorem at_small (d : B.group) (h : ι (B.localMap d) ∈ B.small) : ρ d.val ∈ B.small :=
  (B.decompose (ρ d.val)) ▸ B.small.mul_mem h (show B.away (ρ d.val) ∈ B.small from d.property)

omit [IsTopologicalGroup G] in
theorem away_mem {g : G} (h : g ∈ U) : B.away g ∈ U :=
  U.mul_mem (U.inv_mem (B.le (B.integral g h))) h

omit [IsTopologicalGroup G] in
theorem split (a : R) (m : ∃ h, (ι h)⁻¹ * ρ a ∈ U) :
    a ∈ B.group ∨ r⁻¹ * a ∈ B.group := by
  obtain ⟨h,e⟩ := m
  have mem := B.away_mem e
  rw [map_mul,map_inv,B.omit_place,inv_one,one_mul] at mem
  rcases B.cosets _ mem with s|s
  · exact Or.inl s
  right
  change B.away (ρ (r⁻¹ * a)) ∈ B.small
  rw [map_mul,map_inv,map_mul,map_inv]
  have c := B.commute (π (ρ r)) (B.away (ρ a)) (by
    change π ((ι (π (ρ a)))⁻¹ * ρ a) = 1
    rw [map_mul,map_inv,B.right,inv_mul_cancel])
  change ((ι (π (ρ r)))⁻¹ * ρ r)⁻¹ * _ ∈ B.small
  rw [mul_inv_rev,inv_inv,mul_assoc,c.eq,← mul_assoc]
  exact B.small.mul_mem s (B.integral _ B.reflection)

end Level
end
end ACSP.Theta
