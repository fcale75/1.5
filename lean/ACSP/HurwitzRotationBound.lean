import ACSP.HurwitzTetrahedral
import ACSP.HurwitzCollection

/-!
# At most 288 rotations in the abstract cusp presentation

No matrix calculation or faithfulness assumption enters this bound.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]
open scoped Classical

namespace Thirteen

def vertex : Thirteen Cusp :=
  ⟨PresentedGroup.of 0,
   PresentedGroup.of 1,
   PresentedGroup.of 2,
   PresentedGroup.of 3,
   PresentedGroup.of 4,
   PresentedGroup.of 5,
   PresentedGroup.of 6,
   PresentedGroup.of 7,
   PresentedGroup.of 8,
   PresentedGroup.of 9,
   PresentedGroup.of 10,
   PresentedGroup.of 11,1⟩

theorem vertex_relations : ∀ g ∈ vertex.full.drop 3, g = 1 := by
  intro g hg
  have e := cusp_map FreeGroup.of (PresentedGroup.mk cuspRels)
  change g ∈ cuspWords ((PresentedGroup.mk cuspRels) ∘ FreeGroup.of) at hg
  rw [← e] at hg
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
  exact PresentedGroup.one_of_mem hz

theorem short_ok : ∀ g ∈ vertex.short, g = 1 := by
  have e := vertex_relations
  change ∀ g ∈ _ :: _ :: _ :: _ :: vertex.short, g = 1 at e
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons] at e
  exact e.2.2.2.2

def R : Set Cusp := {vertex.i,vertex.r}
def C : Set Cusp := {vertex.u,vertex.c}
def rotationsSet : Set Cusp := R ∪ C

theorem first_pair : Tetrahedral vertex.i vertex.r :=
  ⟨short_ok _ (List.getElem_mem (show 0 < vertex.short.length from by change 0 < 68; decide)),
   mul_inv_eq_one.mp (by rw [← inv_pow]; exact short_ok _ (List.getElem_mem (show 1 < vertex.short.length from by change 1 < 68; decide))),
   short_ok _ (List.getElem_mem (show 2 < vertex.short.length from by change 2 < 68; decide))⟩

theorem second_pair : Tetrahedral vertex.u vertex.c := by
  have e : vertex.u ^ 2 = 1 := short_ok _ (List.getElem_mem (show 4 < vertex.short.length from by change 4 < 68; decide))
  have f : vertex.c ^ 3 = 1 := short_ok _ (List.getElem_mem (show 5 < vertex.short.length from by change 5 < 68; decide))
  exact ⟨by rw [show 4 = 2*2 by decide,pow_mul,e,one_pow],e.trans f.symm,
    short_ok _ (List.getElem_mem (show 6 < vertex.short.length from by change 6 < 68; decide))⟩

theorem r6 : vertex.r ^ 6 = 1 := by
  rw [show 6 = 3*2 by decide,pow_mul,← first_pair.central,← pow_mul,first_pair.order]

theorem c3 : vertex.c ^ 3 = 1 := short_ok _ (List.getElem_mem (show 5 < vertex.short.length from by change 5 < 68; decide))

theorem rotation_torsion (a : Cusp) (ha : a ∈ rotationsSet) :
    ∃ m : ℕ, a ^ (m+1) = 1 := by
  simp only [rotationsSet,R,C,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with (rfl | rfl) | (rfl | rfl)
  · exact ⟨3,first_pair.order⟩
  · exact ⟨5,r6⟩
  · exact ⟨3,second_pair.order⟩
  · exact ⟨2,c3⟩

theorem rotation_action (a : Cusp) (ha : a ∈ C) : Preserves R a := by
  have ri : vertex.i ∈ Subgroup.closure R := Subgroup.subset_closure (by simp [R])
  have rr : vertex.r ∈ Subgroup.closure R := Subgroup.subset_closure (by simp [R])
  have iu : Commute vertex.i vertex.u := (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 7 < vertex.short.length from by change 7 < 68; decide)))
  have rc : Commute vertex.r vertex.c := (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 8 < vertex.short.length from by change 8 < 68; decide)))
  have ur : vertex.u * vertex.r * vertex.u⁻¹ = vertex.i * vertex.r ^ 4 * vertex.i :=
    mul_inv_eq_one.mp (short_ok _ (List.getElem_mem (show 9 < vertex.short.length from by change 9 < 68; decide)))
  have ci : vertex.c * vertex.i * vertex.c⁻¹ = vertex.r * vertex.i * vertex.r⁻¹ :=
    mul_inv_eq_one.mp (short_ok _ (List.getElem_mem (show 10 < vertex.short.length from by change 10 < 68; decide)))
  intro b hb
  simp only [R,C,Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rwa [iu.symm.mul_inv_cancel]
  · rw [ur]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ri (Subgroup.pow_mem _ rr _)) ri
  · rw [ci]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ rr ri) (Subgroup.inv_mem _ rr)
  · rwa [rc.symm.mul_inv_cancel]

def rotationForms : Finset Cusp :=
  ((Tetrahedral.forms vertex.i vertex.r 6) ×ˢ
   (Tetrahedral.forms vertex.u vertex.c 3)).image (fun t => t.1*t.2)

theorem rotation_bound : rotationForms.card ≤ 288 := by
  unfold rotationForms
  apply Finset.card_image_le.trans
  rw [Finset.card_product]
  exact Nat.mul_le_mul (Tetrahedral.bound _ _ _) (Tetrahedral.bound _ _ _)

theorem rotation_forms {g : Cusp} (hg : g ∈ Subgroup.closure rotationsSet) :
    g ∈ rotationForms := by
  obtain ⟨a,ha,b,hb,e⟩ := collect_blocks (S := R) (T := C)
    (fun c hc => ⟨rotation_action c hc,(rotation_action c hc).inverse
      (rotation_torsion c (.inr hc))⟩) hg
  exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr
    ⟨first_pair.contains (by decide) r6 ha,second_pair.contains (by decide) c3 hb⟩,e⟩

end Thirteen

end
end ACSP.Hurwitz.Words
