import ACSP.BoundedCharacters
import ACSP.InvertedAbelianAction
import ACSP.LocalAbelianOrder

/-! # Restriction at a place with finite abelianization after inversion

The characters whose classes split locally factor through the image
of the original kernel in the abelianization after inversion.
-/
namespace ACSP.Arithmetic
open Topology Kernel Detection
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [TopologicalSpace L] [IsTopologicalGroup L] [BaireSpace L]
    {ρ : R →* G} {U : OpenSubgroup G}

theorem dvd_of_central_abelianization (dense : DenseRange ρ)
    (central : ∀ (g : GroupOf ρ U) (x : (p ρ U).ker), q _ (g • x) = q _ x)
    (cp : IsCompact (U : Set G)) (v : Factor L G) [Group.IsPerfect L]
    [IsClosed (v.incl.range : Set G)] (inc : Continuous v.incl) (pr : Continuous v.proj)
    (W : OpenSubgroup G) (cw : IsCompact (W : Set G)) :
    letI := v.normal
    let H := v.incl.range
    let σ := (QuotientGroup.mk' H).comp ρ
    Nat.card (Ab (congruence ρ U cp).ker) ∣
      Nat.card (Ab (p σ (awayLevel W H)).ker) * Nat.card (LocalH2 L) := by
  have := v.normal
  let H := v.incl.range
  let σ := (QuotientGroup.mk' H).comp ρ
  let V := awayLevel W H
  have : Group.IsPerfect H := Group.IsPerfect.ofSurjective
    (f := v.incl.rangeRestrict) v.incl.rangeRestrict_surjective
  obtain ⟨F,_,sq,kill⟩ := inverted_ab_projection ρ U W H cp cw dense
  let D : (p ρ U).ker →* (p σ V).ker := (F.comp (p ρ U).ker.subtype).codRestrict _ (by
    intro x
    change p σ V (F x.val) = 1
    exact (congrFun sq x.val).trans ((congrArg (QuotientGroup.mk' H)
      (MonoidHom.mem_ker.mp x.property)).trans (map_one _)))
  let φ := (Kernel.q _).comp D
  have ct : Continuous (p ρ U) := projection_continuous _ _
  obtain ⟨sur,op,_⟩ := properties ρ U cp dense
  have := compact_kernel ρ U cp
  have := open_basis (p ρ U).ker
  have pick (f : circleGroup (GroupOf ρ U) (p ρ U).ker) :=
    cocycle_of_character (ρ := ρ) (j ρ U) (fun _ => rfl)
      ct op sur (level ρ U) (level_open ρ U) (compact ρ U cp) f
  choose b hb using pick
  let δ : circleGroup (GroupOf ρ U) (p ρ U).ker →+ Meta ρ :=
    AddMonoidHom.mk' (fun f => metaClass ρ (b f))
      (fun f g => ((hb (f+g)).unique (op.isQuotientMap ct sur)
        ((hb f).add (hb g))).trans (map_add _ _ _))
  let res := (toLocal ρ v inc).comp ((borelComparison ρ).comp δ)
  have dvd : Nat.card res.ker ∣ Nat.card (Ab (p σ V).ker) := by
    apply characters_dvd_image φ res.ker
    intro f hf x hx
    exact (hb f).zero_on_closure v inc pr ct hf x
      (kill (D x) ((QuotientGroup.eq_one_iff _).mp hx) _ rfl)
  rw [Nat.card_congr (abEquiv (kernelEquiv ρ U cp)).toEquiv,
    ab_card_characters central,← Nat.card_coe_set_eq]
  change Nat.card (circleGroup (GroupOf ρ U) (p ρ U).ker) ∣ _
  rw [res.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange res).toEquiv,mul_comm]
  exact Nat.mul_dvd_mul dvd res.range.card_addSubgroup_dvd_card

theorem PrimeInvariance.dvd_after_inversion (h : PrimeInvariance ρ U)
    (cp : IsCompact (U : Set G)) (v : Factor L G) [Group.IsPerfect L]
    [IsClosed (v.incl.range : Set G)] (inc : Continuous v.incl) (pr : Continuous v.proj)
    (W : OpenSubgroup G) (cw : IsCompact (W : Set G)) :
    letI := v.normal
    let H := v.incl.range
    let σ := (QuotientGroup.mk' H).comp ρ
    Nat.card (Ab (congruence ρ U cp).ker) ∣
      Nat.card (Ab (p σ (awayLevel W H)).ker) * Nat.card (LocalH2 L) :=
  dvd_of_central_abelianization h.dense (h.central cp) cp v inc pr W cw

end
end ACSP.Arithmetic
