import ACSP.HurwitzTranslationForms

/-!
# Normal forms in the abstract cusp group

Each of the thirty-two conjugation relations has right side in the
translation subgroup. Move all rotations to the right, then use seven
integer exponents and one of at most 288 rotation words.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]
open scoped Classical

namespace Thirteen

set_option maxHeartbeats 1500000 in
theorem acts_on_translations (a : Cusp) (ha : a ∈ rotationsSet) :
    Preserves allTranslations a := by
  let N := Subgroup.closure allTranslations
  have incl : ∀ b ∈ allTranslations, b ∈ N := fun _ hb => Subgroup.subset_closure hb
  have htk : vertex.tk ∈ N := incl _ (by
    simp [allTranslations,translations,withI,withJ,withSigma,verticals])
  have ht : vertex.t ∈ N := incl _ (by
    simp [allTranslations,translations,withI,withJ,withSigma,verticals])
  have hti : vertex.ti ∈ N := incl _ (by
    simp [allTranslations,translations,withI,withJ,withSigma,verticals])
  have htj : vertex.tj ∈ N := incl _ (by
    simp [allTranslations,translations,withI,withJ,withSigma,verticals])
  have hts : vertex.ts ∈ N := incl _ (by
    simp [allTranslations,translations,withI,withJ,withSigma,verticals])
  have hp : vertex.p ∈ N := incl _ (by
    simp [allTranslations,translations,withI,withJ,withSigma,verticals])
  have hq : vertex.q ∈ N := incl _ (by
    simp [allTranslations,translations,withI,withJ,withSigma,verticals])
  have hk : vertex.k ∈ N := incl _ (by
    simp [allTranslations,translations,withI,withJ,withSigma,verticals])
  have act (x y z : Cusp) (hz : z ∈ N) (e : x * y * x⁻¹ * z⁻¹ = 1) :
      x * y * x⁻¹ ∈ N := by rw [mul_inv_eq_one.mp e]; exact hz
  have rel (j : ℕ) (hj : j < 72) :
      (vertex.full.drop 3)[j]'(show j < (vertex.full.drop 3).length from hj) = 1 :=
    vertex_relations _ (List.getElem_mem _)
  intro y hy
  simp only [rotationsSet,R,C,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  simp only [allTranslations,translations,withI,withJ,withSigma,verticals,
    Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases ha with (rfl | rfl) | (rfl | rfl) <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact act _ _ _ (N.mul_mem (N.mul_mem (N.mul_mem (N.inv_mem htj) hp) hq) hk)
      (rel 46 (by decide))
  · exact act _ _ _ hti
      (rel 0 (by decide))
  · exact act _ _ _ (N.mul_mem (N.mul_mem (N.mul_mem (N.inv_mem ht) hp) hq) hk)
      (rel 44 (by decide))
  · exact act _ _ _ htk
      (rel 45 (by decide))
  · exact act _ _ _ (N.mul_mem (N.mul_mem (N.mul_mem (N.mul_mem (N.inv_mem hts) hti) htk) hq) (N.inv_mem hk))
      (rel 47 (by decide))
  · exact act _ _ _ hp
      (rel 48 (by decide))
  · exact act _ _ _ hq
      (rel 49 (by decide))
  · exact act _ _ _ hk
      (rel 50 (by decide))
  · exact act _ _ _ (N.mul_mem (N.mul_mem (N.mul_mem (N.mul_mem (N.inv_mem ht) (N.inv_mem htj)) hts) hp) (N.pow_mem hq 2))
      (rel 53 (by decide))
  · exact act _ _ _ hts
      (rel 1 (by decide))
  · exact act _ _ _ (N.mul_mem (N.mul_mem (N.mul_mem (N.mul_mem (N.inv_mem ht) (N.inv_mem htk)) hts) hq) (N.pow_mem hk 2))
      (rel 51 (by decide))
  · exact act _ _ _ (N.mul_mem (N.mul_mem (N.mul_mem (N.mul_mem (N.inv_mem ht) (N.inv_mem hti)) hts) (N.pow_mem hp 2)) hk)
      (rel 52 (by decide))
  · exact act _ _ _ (N.mul_mem (N.inv_mem ht) hts)
      (rel 54 (by decide))
  · exact act _ _ _ hp
      (rel 55 (by decide))
  · exact act _ _ _ hq
      (rel 56 (by decide))
  · exact act _ _ _ hk
      (rel 57 (by decide))
  · exact act _ _ _ (N.mul_mem (N.inv_mem htk) hp)
      (rel 61 (by decide))
  · exact act _ _ _ (N.mul_mem (N.mul_mem ht (N.inv_mem hq)) (N.inv_mem hk))
      (rel 58 (by decide))
  · exact act _ _ _ (N.mul_mem (N.mul_mem hti (N.inv_mem hq)) (N.inv_mem hk))
      (rel 59 (by decide))
  · exact act _ _ _ (N.mul_mem (N.inv_mem htj) hp)
      (rel 60 (by decide))
  · exact act _ _ _ (N.mul_mem (N.mul_mem (N.mul_mem (N.inv_mem htj) (N.inv_mem htk)) hts) hq)
      (rel 62 (by decide))
  · exact act _ _ _ hp
      (rel 63 (by decide))
  · exact act _ _ _ (N.inv_mem hq)
      (rel 64 (by decide))
  · exact act _ _ _ (N.inv_mem hk)
      (rel 65 (by decide))
  · exact act _ _ _ hti
      (rel 69 (by decide))
  · exact act _ _ _ ht
      (rel 66 (by decide))
  · exact act _ _ _ htj
      (rel 67 (by decide))
  · exact act _ _ _ htk
      (rel 68 (by decide))
  · exact act _ _ _ hts
      (rel 70 (by decide))
  · exact act _ _ _ hq
      (rel 2 (by decide))
  · exact act _ _ _ hk
      (rel 3 (by decide))
  · exact act _ _ _ hp
      (rel 71 (by decide))

theorem vertex_generated (g : Cusp) :
    g ∈ Subgroup.closure (allTranslations ∪ rotationsSet) := by
  let S := Subgroup.closure (allTranslations ∪ rotationsSet)
  have le : Subgroup.closure (Set.range (PresentedGroup.of : Fin 12 → Cusp)) ≤ S := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    apply Subgroup.subset_closure
    have e : PresentedGroup.of j = vertex.first j := by fin_cases j <;> rfl
    rw [e]
    fin_cases j
    · change vertex.i ∈ allTranslations ∪ rotationsSet
      exact .inr (by simp [rotationsSet,R,C])
    · change vertex.r ∈ allTranslations ∪ rotationsSet
      exact .inr (by simp [rotationsSet,R,C])
    · change vertex.u ∈ allTranslations ∪ rotationsSet
      exact .inr (by simp [rotationsSet,R,C])
    · change vertex.c ∈ allTranslations ∪ rotationsSet
      exact .inr (by simp [rotationsSet,R,C])
    · change vertex.t ∈ allTranslations ∪ rotationsSet
      exact .inl (by simp [allTranslations,translations,withI,withJ,withSigma,verticals])
    · change vertex.ti ∈ allTranslations ∪ rotationsSet
      exact .inl (by simp [allTranslations,translations,withI,withJ,withSigma,verticals])
    · change vertex.tj ∈ allTranslations ∪ rotationsSet
      exact .inl (by simp [allTranslations,translations,withI,withJ,withSigma,verticals])
    · change vertex.tk ∈ allTranslations ∪ rotationsSet
      exact .inl (by simp [allTranslations,translations,withI,withJ,withSigma,verticals])
    · change vertex.ts ∈ allTranslations ∪ rotationsSet
      exact .inl (by simp [allTranslations,translations,withI,withJ,withSigma,verticals])
    · change vertex.p ∈ allTranslations ∪ rotationsSet
      exact .inl (by simp [allTranslations,translations,withI,withJ,withSigma,verticals])
    · change vertex.q ∈ allTranslations ∪ rotationsSet
      exact .inl (by simp [allTranslations,translations,withI,withJ,withSigma,verticals])
    · change vertex.k ∈ allTranslations ∪ rotationsSet
      exact .inl (by simp [allTranslations,translations,withI,withJ,withSigma,verticals])
  rw [PresentedGroup.closure_range_of] at le
  exact le (Subgroup.mem_top g)

theorem cusp_form (g : Cusp) :
    ∃ a b c d u v w : ℤ, ∃ l ∈ Subgroup.closure rotationsSet, g = wordN a b c d u v w * l := by
  obtain ⟨n,hn,l,hl,e⟩ := collect_blocks (S := allTranslations) (T := rotationsSet)
    (fun x hx => ⟨acts_on_translations x hx,(acts_on_translations x hx).inverse
      (rotation_torsion x hx)⟩) (vertex_generated g)
  obtain ⟨a,b,c,d,u,v,w,rfl⟩ := translation_forms hn
  exact ⟨a,b,c,d,u,v,w,l,hl,e.symm⟩

end Thirteen

end
end ACSP.Hurwitz.Words
