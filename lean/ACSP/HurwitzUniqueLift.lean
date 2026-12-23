import ACSP.HurwitzProjectivePowers

/-! # The unique integral lift of a class in the projective congruence group -/
namespace ACSP.Hurwitz.Arithmetic
open Matrix
noncomputable section
open Quaternion Words FiniteModel

theorem lifted_mem (cover : HoroballCover) (m : ℕ) (g : Linear) :
    g ∈ liftedGamma m ↔ cubic (liftWords cover g) = 1 ∧ Congruent m g := by
  change (deltaTwo _ (third_root omegaThree) (project g) = 1 ∧ Congruent m g) ↔ _
  rw [← recover_linear cover g,determinant_kernel]

def liftProjection (m : ℕ) : liftedGamma m →* gamma m :=
  (project.comp (liftedGamma m).subtype).codRestrict (gamma m)
    (fun g => ⟨g.property.1,g.val,g.property.2,rfl⟩)

theorem project_level (m : ℕ) : (liftedGamma m).map project = gamma m := by
  ext g
  constructor
  · rintro ⟨a,h,rfl⟩
    exact (liftProjection m ⟨a,h⟩).property
  rintro ⟨h,a,ha,rfl⟩
  exact ⟨a,⟨h,ha⟩,rfl⟩

def uniqueLift {m : ℕ} (large : 2 < m) : liftedGamma m ≃* gamma m := by
  apply MulEquiv.ofBijective (liftProjection m)
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro x h
    have hx : project x.val = 1 := congrArg Subtype.val h
    have one := ((project_eq_one _).mp hx).resolve_right (unique_sign large x.property.2)
    exact Subtype.ext (mat_inj one)
  intro y
  have hy : y.val ∈ (liftedGamma m).map project :=
    (congrArg (fun U : Subgroup Projective => y.val ∈ U) (project_level m)).mpr y.property
  obtain ⟨x,hx,e⟩ := hy
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

end
end ACSP.Hurwitz.Arithmetic
