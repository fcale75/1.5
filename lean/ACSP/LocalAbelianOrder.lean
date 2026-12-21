import ACSP.InvariantDual
import ACSP.NormalSubgroups
import ACSP.ChangeInvertedLevel
import ACSP.MetaplecticOrder

/-! # Bounding the abelianization by global and local cohomology -/
namespace ACSP.Arithmetic
open Topology Kernel Detection
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L]

/-- A dense image of a perfect group forces perfectness under the
normal subgroup theorem, including when the target is trivial. -/
theorem perfect_local [Group.IsPerfect R] [TopologicalSpace L] [T2Space L]
    (f : R →* L) (dense : DenseRange f) (normal : CentralOrFull L) : Group.IsPerfect L := by
  by_cases h : ∀ x : L, x ∈ Subgroup.center L
  · let : CommGroup L :=
      { (inferInstance : Group L) with mul_comm := fun x y => Subgroup.mem_center_iff.mp (h y) x }
    have eq (x : L) : x = 1 :=
      dense.induction_on x (isClosed_singleton (X := L) (x := 1))
        (fun r => Abelianization.commutator_subset_ker f Group.IsPerfect.mem_commutator)
    exact ⟨top_unique fun x _ => (eq x).symm ▸ (commutator L).one_mem⟩
  obtain ⟨x,hx⟩ := not_forall.mp h
  exact normal.perfect hx

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [TopologicalSpace L] [IsTopologicalGroup L] [BaireSpace L]
    {ρ : R →* G} {U : OpenSubgroup G}

omit [SecondCountableTopology G] in
theorem PrimeInvariance.card_characters (h : PrimeInvariance ρ U)
    (cp : IsCompact (U : Set G)) :
    Nat.card (Ab (congruence ρ U cp).ker) = (circleCharacters (GroupOf ρ U) (p ρ U).ker).ncard := by
  have := compact_kernel ρ U cp
  have := open_basis (p ρ U).ker
  rw [Nat.card_congr (abEquiv (kernelEquiv ρ U cp)).toEquiv]
  exact ab_card_characters (h.central cp)


/-- Transgression is injective, without any hypothesis on the order of
the metaplectic kernel. -/
theorem PrimeInvariance.transgression_embedding (h : PrimeInvariance ρ U)
    (cp : IsCompact (U : Set G)) :
    ∃ δ : circleGroup (GroupOf ρ U) (p ρ U).ker →+ MeasurableMeta ρ,
      Function.Injective δ ∧ ∀ f b, Transgressed (p ρ U) f b →
        δ f = borelComparison ρ (metaClass ρ b) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := cp.locallyCompactSpace_of_mem_nhds_of_group (U.isOpen.mem_nhds U.one_mem)
  have := h.perfect
  have := compact_kernel ρ U cp
  have ct : Continuous (p ρ U) := projection_continuous _ _
  obtain ⟨sur,op,_⟩ := properties ρ U cp h.dense
  have q := op.isQuotientMap ct sur
  have pick (f : circleGroup (GroupOf ρ U) (p ρ U).ker) :=
    cocycle_of_character (ρ := ρ) (j ρ U) (fun _ => rfl)
      ct op sur (level ρ U) (level_open ρ U) (compact ρ U cp) f
  choose b hb using pick
  let δ : circleGroup (GroupOf ρ U) (p ρ U).ker →+ Meta ρ :=
    AddMonoidHom.mk' (fun f => metaClass ρ (b f))
      (fun f g => ((hb (f+g)).unique q ((hb f).add (hb g))).trans (map_add _ _ _))
  refine ⟨(borelComparison ρ).comp δ,?_,fun f d hd => congrArg (borelComparison ρ)
    ((hb f).unique q hd)⟩
  apply (comparison_injective ρ).comp (f := δ)
  intro f g eq
  obtain ⟨χ,hχ,res⟩ := Transgressed.fiber ct (hb f) (hb g) eq
  apply Subtype.ext
  funext x
  apply sub_eq_zero.mp
  rw [res,perfect_completion (j ρ U) (rational_dense _ _) χ hχ]
  rfl

theorem PrimeInvariance.dvd_metaplectic (h : PrimeInvariance ρ U)
    (cp : IsCompact (U : Set G)) :
    Nat.card (Ab (congruence ρ U cp).ker) ∣ Nat.card (MeasurableMeta ρ) := by
  obtain ⟨δ,inj,_⟩ := h.transgression_embedding cp
  rw [h.card_characters cp,← Nat.card_coe_set_eq]
  change Nat.card (circleGroup (GroupOf ρ U) (p ρ U).ker) ∣ _
  exact AddSubgroup.card_dvd_of_injective δ inj

theorem PrimeInvariance.finite_of_metaplectic (h : PrimeInvariance ρ U)
    (cp : IsCompact (U : Set G)) (fin : Finite (MeasurableMeta ρ)) :
    Finite (Ab (congruence ρ U cp).ker) :=
  Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' (h.dvd_metaplectic cp))

theorem PrimeInvariance.dvd_local (h : PrimeInvariance ρ U)
    (cp : IsCompact (U : Set G)) (v : Factor L G) [Group.IsPerfect L]
    (csp : InvertedCSP ρ v.incl.range U) (inc : Continuous v.incl) (pr : Continuous v.proj) :
    Nat.card (Ab (congruence ρ U cp).ker) ∣ Nat.card (LocalH2 L) := by
  rw [h.card_characters cp]
  exact invariant_dvd_local ρ U v cp h.dense csp inc pr

section
variable {ι : Type} {N : LocalGroups ι} {δ : R →* N.H} {V : OpenSubgroup N.H}
    [SecondCountableTopology N.H]

theorem PrimeInvariance.invariant_dvd_at (h : PrimeInvariance δ V) (cp : IsCompact (V : Set N.H))
    {v : ι} (normal : CentralOrFull (N.G v)) (higher : InvertedAt δ v) :
    (circleCharacters (GroupOf δ V) (p δ V).ker).ncard ∣ Nat.card (LocalH2 (N.G v)) := by
  have := h.perfect
  have onto : Function.Surjective (N.factor v).proj :=
    fun y => ⟨(N.factor v).incl y,(N.factor v).left y⟩
  have : Group.IsPerfect (N.G v) := perfect_local ((N.factor v).proj.comp δ)
    (onto.denseRange.comp h.dense (N.projection v)) normal
  have k : IsCompact (N.K v : Set (N.G v)) := isCompact_iff_compactSpace.mpr (N.compact v)
  have := k.locallyCompactSpace_of_mem_nhds_of_group ((N.K v).isOpen.mem_nhds (N.K v).one_mem)
  exact invariant_dvd_local δ V (N.factor v) cp h.dense (higher.level V) (N.inclusion v) (N.projection v)

theorem PrimeInvariance.dvd_at (h : PrimeInvariance δ V) (cp : IsCompact (V : Set N.H))
    {v : ι} (normal : CentralOrFull (N.G v)) (higher : InvertedAt δ v) :
    Nat.card (Ab (congruence δ V cp).ker) ∣ Nat.card (LocalH2 (N.G v)) := by
  rw [h.card_characters cp]
  exact h.invariant_dvd_at cp normal higher

theorem PrimeInvariance.finite_at (h : PrimeInvariance δ V) (cp : IsCompact (V : Set N.H))
    {v : ι} (normal : CentralOrFull (N.G v)) (higher : InvertedAt δ v)
    (fin : Finite (LocalH2 (N.G v))) :
    Finite (Ab (congruence δ V cp).ker) :=
  Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' (h.dvd_at cp normal higher))

end
end
end ACSP.Arithmetic
