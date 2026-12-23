import ACSP.HurwitzRotationBound
import ACSP.HurwitzCyclicStep

/-!
# Seven exponents for the translations

First eliminate the horizontal generator for k. The other four
horizontal generators commute modulo the three vertical translations.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]
open scoped Classical

namespace Thirteen

def verticals : Set Cusp := {vertex.p,vertex.q,vertex.k}
def withSigma := insert vertex.ts verticals
def withJ := insert vertex.tj withSigma
def withI := insert vertex.ti withJ
def horizontal : Set Cusp := {vertex.t,vertex.ti,vertex.tj,vertex.ts}
def translations := insert vertex.t withI
def allTranslations := insert vertex.tk translations

theorem remove_k : vertex.tk ∈ Subgroup.closure translations := by
  have e : vertex.t * vertex.ti * vertex.tj * vertex.tk =
      vertex.ts ^ 2 * vertex.p * vertex.q⁻¹ * vertex.k :=
    mul_inv_eq_one.mp (short_ok _ (List.getElem_mem (show 39 < vertex.short.length from by change 39 < 68; decide)))
  have mem : ∀ y ∈ translations, y ∈ Subgroup.closure translations :=
    fun _ hy => Subgroup.subset_closure hy
  have a : vertex.t * vertex.ti * vertex.tj ∈ Subgroup.closure translations := by
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (mem _ ?_) (mem _ ?_)) (mem _ ?_) <;>
      simp [translations,withI,withJ]
  rw [← (Subgroup.closure translations).mul_mem_cancel_left a,e]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.pow_mem _ (mem _ ?_) _) (mem _ ?_)) (Subgroup.inv_mem _ (mem _ ?_))) (mem _ ?_)
    <;> simp [translations,withI,withJ,withSigma,verticals]

theorem central_vertical (x : Cusp) (hx : x ∈ horizontal) (y : Cusp) (hy : y ∈ verticals) :
    Commute x y := by
  simp only [horizontal,verticals,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 11 < vertex.short.length from by change 11 < 68; decide)))
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 12 < vertex.short.length from by change 12 < 68; decide)))
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 13 < vertex.short.length from by change 13 < 68; decide)))
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 14 < vertex.short.length from by change 14 < 68; decide)))
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 15 < vertex.short.length from by change 15 < 68; decide)))
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 16 < vertex.short.length from by change 16 < 68; decide)))
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 17 < vertex.short.length from by change 17 < 68; decide)))
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 18 < vertex.short.length from by change 18 < 68; decide)))
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 19 < vertex.short.length from by change 19 < 68; decide)))
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 23 < vertex.short.length from by change 23 < 68; decide)))
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 24 < vertex.short.length from by change 24 < 68; decide)))
  · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 25 < vertex.short.length from by change 25 < 68; decide)))

theorem central_all (x : Cusp) (hx : x ∈ horizontal) {y : Cusp}
    (hy : y ∈ Subgroup.closure verticals) : Commute x y := by
  have le : Subgroup.closure verticals ≤ Subgroup.centralizer {x} := by
    apply (Subgroup.closure_le _).mpr
    exact fun z hz => Subgroup.mem_centralizer_singleton_iff.mpr (central_vertical x hx z hz).symm
  exact (Commute.symm (Subgroup.mem_centralizer_singleton_iff.mp (le hy)))

theorem vertical_form {g : Cusp} (hg : g ∈ Subgroup.closure verticals) :
    ∃ a b c : ℤ, g = vertex.p ^ a * vertex.q ^ b * vertex.k ^ c := by
  have p : ∀ y ∈ ({vertex.q,vertex.k} : Set Cusp), Commute vertex.p y := by
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 26 < vertex.short.length from by change 26 < 68; decide)))
    · exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 27 < vertex.short.length from by change 27 < 68; decide)))
  have q : ∀ y ∈ ({vertex.k} : Set Cusp), Commute vertex.q y := by
    intro y hy
    rw [show y = vertex.k from hy]
    exact (bracket_comm _ _).mp (short_ok _ (List.getElem_mem (show 28 < vertex.short.length from by change 28 < 68; decide)))
  obtain ⟨a,u,hu,rfl⟩ := collect_commuting p hg
  obtain ⟨b,v,hv,rfl⟩ := collect_commuting q hu
  obtain ⟨c,rfl⟩ := Subgroup.mem_closure_singleton.mp hv
  exact ⟨a,b,c,(mul_assoc _ _ _).symm⟩

theorem peel {S : Set Cusp} {x g : Cusp}
    (hx : x ∈ horizontal) (incl : verticals ⊆ S)
    (pair : ∀ y ∈ S, y ∉ verticals → bracket x y ∈ Subgroup.closure verticals)
    (hg : g ∈ Subgroup.closure (insert x S)) :
    ∃ n : ℤ, ∃ y ∈ Subgroup.closure S, g = x^n * y := by
  apply collect_power _ hg
  intro y hy
  have e : bracket x y ∈ Subgroup.closure verticals := by
    by_cases v : y ∈ verticals
    · rw [(bracket_comm _ _).mpr (central_vertical x hx _ v)]
      exact Subgroup.one_mem _
    exact pair y hy v
  exact ⟨Subgroup.closure_mono incl e,central_all x hx e⟩

def wordN (a b c d u v w : ℤ) : Cusp :=
  vertex.t ^ a * vertex.ti ^ b * vertex.tj ^ c * vertex.ts ^ d *
    vertex.p ^ u * vertex.q ^ v * vertex.k ^ w

theorem translation_forms {g : Cusp} (hg : g ∈ Subgroup.closure allTranslations) :
    ∃ a b c d u v w : ℤ, g = wordN a b c d u v w := by
  have le : Subgroup.closure allTranslations ≤ Subgroup.closure translations := by
    apply (Subgroup.closure_le _).mpr
    rintro y (e | hy)
    · rw [e]; exact remove_k
    exact Subgroup.subset_closure hy
  let Z := Subgroup.closure verticals
  have p : vertex.p ∈ Z := Subgroup.subset_closure (by simp [verticals])
  have q : vertex.q ∈ Z := Subgroup.subset_closure (by simp [verticals])
  have k : vertex.k ∈ Z := Subgroup.subset_closure (by simp [verticals])
  have t : ∀ y ∈ withI, y ∉ verticals → bracket vertex.t y ∈ Z := by
    intro y hy v
    simp only [withI,withJ,withSigma,Set.mem_insert_iff] at hy
    rcases hy with rfl | rfl | rfl | e
    · have e : bracket vertex.t vertex.ti = vertex.p⁻¹ ^ 2 := mul_inv_eq_one.mp
        (short_ok _ (List.getElem_mem (show 29 < vertex.short.length from by change 29 < 68; decide)))
      rw [e]; exact Z.pow_mem (Z.inv_mem p) _
    · have e : bracket vertex.t vertex.tj = vertex.q⁻¹ ^ 2 := mul_inv_eq_one.mp
        (short_ok _ (List.getElem_mem (show 30 < vertex.short.length from by change 30 < 68; decide)))
      rw [e]; exact Z.pow_mem (Z.inv_mem q) _
    · have e : bracket vertex.t vertex.ts = vertex.p⁻¹ * vertex.q⁻¹ * vertex.k⁻¹ :=
        mul_inv_eq_one.mp (short_ok _ (List.getElem_mem (show 32 < vertex.short.length from by change 32 < 68; decide)))
      rw [e]; exact Z.mul_mem (Z.mul_mem (Z.inv_mem p) (Z.inv_mem q)) (Z.inv_mem k)
    exact (v e).elim
  have i : ∀ y ∈ withJ, y ∉ verticals → bracket vertex.ti y ∈ Z := by
    intro y hy v
    simp only [withJ,withSigma,Set.mem_insert_iff] at hy
    rcases hy with rfl | rfl | e
    · have e : bracket vertex.ti vertex.tj = vertex.k ^ 2 := mul_inv_eq_one.mp
        (short_ok _ (List.getElem_mem (show 33 < vertex.short.length from by change 33 < 68; decide)))
      rw [e]; exact Z.pow_mem k _
    · have e : bracket vertex.ti vertex.ts = vertex.p * vertex.q⁻¹ * vertex.k :=
        mul_inv_eq_one.mp (short_ok _ (List.getElem_mem (show 36 < vertex.short.length from by change 36 < 68; decide)))
      rw [e]; exact Z.mul_mem (Z.mul_mem p (Z.inv_mem q)) k
    exact (v e).elim
  have j : ∀ y ∈ withSigma, y ∉ verticals → bracket vertex.tj y ∈ Z := by
    intro y hy v
    rcases hy with e | e
    · rw [e]
      have a : bracket vertex.tj vertex.ts = vertex.p * vertex.q * vertex.k⁻¹ :=
        mul_inv_eq_one.mp (short_ok _ (List.getElem_mem (show 37 < vertex.short.length from by change 37 < 68; decide)))
      rw [a]; exact Z.mul_mem (Z.mul_mem p q) (Z.inv_mem k)
    exact (v e).elim
  obtain ⟨a,l,hl,rfl⟩ := peel (x := vertex.t) (by simp [horizontal])
    (fun _ h => .inr (.inr (.inr h))) t (le hg)
  obtain ⟨b,m,hm,rfl⟩ := peel (x := vertex.ti) (by simp [horizontal])
    (fun _ h => .inr (.inr h)) i hl
  obtain ⟨c,n,hn,rfl⟩ := peel (x := vertex.tj) (by simp [horizontal]) (fun _ h => .inr h) j hm
  obtain ⟨d,o,ho,rfl⟩ := collect_commuting (central_vertical vertex.ts (by simp [horizontal])) hn
  obtain ⟨u,v,w,rfl⟩ := vertical_form ho
  exact ⟨a,b,c,d,u,v,w,by simp only [wordN,mul_assoc]⟩

end Thirteen

end
end ACSP.Hurwitz.Words
