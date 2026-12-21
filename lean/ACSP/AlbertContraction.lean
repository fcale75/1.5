import ACSP.RootContraction
import ACSP.RotationCharacter
import ACSP.AlbertLocalSign

/-! # Choosing the element t for the Albert group at a split place -/
namespace ACSP.Cayley.Double
open Hermitian Detection Topology
noncomputable section

variable {K O D : Type} [NontriviallyNormedField K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O]
    [Ring D] [StarRing D] [Algebra K D] (B : QuaternionModel K D)
    (C : Coordinates K D O) {d : Kˣ} (S : ScalarStar K O) {r : K} (h : r^2 = -(d:K))
local notation "G" => automorphisms (weights d) S

def rotations : Kˣ →* G := (C.subgroup B d S).comp (splitRotation B h)

theorem rotations_formula (u : Kˣ) : IsRotation d (circle h u) (rotations B C S h u) :=
  common_rotation B C (circle h u)

theorem rotations_noncentral (u : Kˣ) (ne : (u:K) ≠ 1) :
    rotations B C S h u ∉ Subgroup.center G := by
  intro central
  have eq := Subgroup.mem_center_iff.mp central (C.subgroup B d S (exchange d))
  rw [rotations,MonoidHom.comp_apply,← map_mul,← map_mul] at eq
  exact rotation_noncentral B h u ne (C.faithful B d S eq)

variable [TopologicalSpace (automorphisms (weights d) S)]
    [IsTopologicalGroup (automorphisms (weights d) S)]
    [Group.IsPerfect (automorphisms (weights d) S)]
    [IsSimpleGroup (automorphisms (weights d) S ⧸ Subgroup.center (automorphisms (weights d) S))]

include B C in
theorem choose_rotation {A : Type} [Group A] [TopologicalSpace A] (v : Factor G A)
    (ct : Continuous v.incl)
    (roots : ∀ τ : Kˣ →* G, (∀ u, IsRotation d (circle h u) (τ u)) → Nonempty (RootGroups τ)) :
    ∃ (u : Kˣ) (t : G), IsRotation d (circle h u) t ∧
      Subgroup.closure (contracted (v.incl.rangeRestrict t)) = ⊤ := by
  obtain ⟨x,pos,lt⟩ := NormedField.exists_norm_lt_one K
  let u := Units.mk0 x (norm_pos_iff.mp pos)
  have ne : (u:K) ≠ 1 := by
    change x ≠ 1
    intro e
    rw [e,norm_one] at lt
    exact lt_irrefl _ lt
  obtain ⟨data⟩ := roots _ (rotations_formula B C S h)
  have gen := data.contraction (u := u) lt (rotations_noncentral B C S h u ne)
  exact ⟨u,_,rotations_formula B C S h u,map_contracted v.incl.rangeRestrict
    (ct.subtype_mk _) v.incl.rangeRestrict_surjective gen⟩

end
end ACSP.Cayley.Double
