import ACSP.HurwitzHeckeDomain

/-! Choose a rational representative of a local double coset and representatives
of its right cosets which are trivial at the specified level. -/
namespace ACSP.Hurwitz.Hecke
open Words
noncomputable section
variable {S L Y : Type} [Group S] [Group L] [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] {V : OpenSubgroup Y}
set_option maxHeartbeats 2000000


structure Away (Q : OpenSubgroup V.toSubgroup) (a : Y) : Prop where
  cosets : ∀ v : V.toSubgroup, ∃ w : V.toSubgroup, w ∈ Q ∧ w⁻¹*v ∈ overlap V a
  unchanged : ∀ x : V.toSubgroup, x ∈ overlap V a →
    ∃ y : V.toSubgroup, y.val = a*x.val*a⁻¹ ∧ y*x⁻¹ ∈ Q

variable {ρ : S →* Y} {Q : OpenSubgroup V.toSubgroup} {a : Y}

theorem rational_rep (dense : DenseRange ρ) (Q : OpenSubgroup V.toSubgroup) (a : Y) :
    ∃ b : S, ∃ u : V.toSubgroup, u ∈ Q ∧ ρ b = u.val * a := by
  have op := V.isOpen.isOpenMap_subtype_val _ Q.isOpen
  obtain ⟨b,u,hu,e⟩ := dense.exists_mem_open
    (op.preimage (continuous_id.mul (continuous_const (y := a⁻¹))))
    ⟨a,1,Q.one_mem,(mul_inv_cancel a).symm⟩
  exact ⟨b,u,hu,by rw [show u.val = ρ b * a⁻¹ from e,inv_mul_cancel_right]⟩

theorem same_overlap (u : V.toSubgroup) (a : Y) :
    overlap V (u.val * a) = overlap V a := by
  ext x
  change (u.val*a)*x.val*(u.val*a)⁻¹ ∈ V ↔ a*x.val*a⁻¹ ∈ V
  rw [mul_inv_rev,← mul_assoc,mul_assoc u.val a,mul_assoc u.val]
  constructor
  · intro h
    have h' := V.mul_mem (V.mul_mem (V.inv_mem u.property) h) u.property
    simp only [← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] at h'
    exact h'
  · intro h
    exact V.mul_mem (V.mul_mem u.property h) (V.inv_mem u.property)

theorem representatives (D : LatticeData ρ V L) (away : Away Q a)
    {b : S} (e : overlap V (ρ b) = overlap V a)
    {N : Subgroup H} (kill : ∀ l, D.localMap l ∈ Q → D.project l ∈ N) :
    ∃ s : Reps (D.domain b), ∀ x, s.r x ∈ N := by
  have each (x : H ⧸ D.domain b) : ∃ h : H, (h : H ⧸ D.domain b) = x ∧ h ∈ N := by
    obtain ⟨l,hl⟩ := D.onto x.out
    obtain ⟨w,hw,hw'⟩ := away.cosets (D.localMap l)
    have op := Q.isOpen.inter ((overlap V a).isOpen.preimage
      (continuous_id.inv.mul (continuous_const (y := D.localMap l))))
    obtain ⟨r,hr,hr'⟩ := D.dense.exists_mem_open op ⟨w,hw,hw'⟩
    refine ⟨D.project r,?_,kill _ hr⟩
    apply Eq.trans _ (QuotientGroup.out_eq' x)
    rw [← hl,QuotientGroup.eq,← map_inv,← map_mul,D.domain_iff]
    change D.localMap (r⁻¹*l) ∈ overlap V (ρ b)
    rw [e,map_mul,map_inv]
    exact hr'
  choose r hr inside using each
  exact ⟨⟨r,hr⟩,inside⟩

end
end ACSP.Hurwitz.Hecke
