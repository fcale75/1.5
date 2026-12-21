import ACSP.CentralAwayFixed

/-!
# The congruence theorem after inversion implies centrality there

After passage to the quotient by H, the open congruence levels are
precisely the images of the original ones. The finite-index formulation
therefore gives triviality of the kernel in the completion away from H.
-/
namespace ACSP.Arithmetic
open Topology
noncomputable section

variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : R →* G} {H : Subgroup G} [H.Normal] {U : OpenSubgroup G}

theorem InvertedCSP.quotient (h : InvertedCSP ρ H U) :
    InvertedCSP ((QuotientGroup.mk' H).comp ρ) ⊥ (awayLevel U H) := by
  unfold InvertedCSP at *
  rw [sup_eq_left.mpr bot_le]
  rw [← away_lattice ρ U H] at h
  intro K fin
  obtain ⟨W,sub⟩ := h K fin
  refine ⟨awayLevel W H,fun x hx => sub x ?_⟩
  rw [sup_eq_left.mpr bot_le] at hx
  change x.val ∈ (W.toSubgroup ⊔ H).comap ρ
  rw [← away_lattice ρ W H]
  exact hx

theorem InvertedCSP.trivial [IsClosed (H : Set G)] [TotallyDisconnectedSpace G]
    (h : InvertedCSP ρ H U) (cp : IsCompact (U : Set G)) :
    (p ((QuotientGroup.mk' H).comp ρ) (awayLevel U H)).ker = ⊥ := by
  have := away_disconnected U H cp
  let σ := (QuotientGroup.mk' H).comp ρ
  let V := awayLevel U H
  have ct : Continuous (QuotientGroup.mk' H) := QuotientGroup.continuous_mk
  have cv : IsCompact (V : Set (G ⧸ H)) := cp.image ct
  have sub := inverted_closure σ (p σ V) (j σ V) (fun _ => rfl) V ⊥
    (projection_continuous _ _) (rational_dense _ _) (compact σ V cv) h.quotient ⊥ bot_le
  apply bot_unique
  intro x hx
  have hx' := sub hx
  rwa [Subgroup.coe_bot,closure_singleton] at hx'

variable {ι : Type} {M : LocalGroups ι}

theorem InvertedAt.centralAway {δ : R →* M.H} {v : ι} (h : InvertedAt δ v) :
    CentralAway δ v := by
  obtain ⟨W,cp,csp⟩ := h
  have := (M.factor v).normal
  have := factor_closed (M.factor v) (M.inclusion v) (M.projection v)
  exact ⟨W,cp,(csp.trivial cp).le.trans bot_le⟩

end
end ACSP.Arithmetic
