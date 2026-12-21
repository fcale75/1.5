import ACSP.AdelicCharacterAction
import ACSP.InvertedProductBound
import ACSP.FiniteInvertedAction
import ACSP.LocalSymplecticBound

/-! # Finiteness from a single split place -/
namespace ACSP.Arithmetic
open Topology Kernel Detection Sp
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : R →* G} {U : OpenSubgroup G}

set_option maxHeartbeats 700000 in
theorem PrimeInvariance.of_fields [Group.IsPerfect R] (dense : DenseRange ρ)
    (van : ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters ρ U k) : PrimeInvariance ρ U := by
  refine ⟨inferInstance,dense,?_⟩
  intro ℓ hp x
  obtain ⟨k,_,_,zero⟩ := van ℓ hp.out
  obtain ⟨f,rfl⟩ := (invariants (GroupOf ρ U) (p ρ U).ker (ZMod ℓ)).mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro g
  apply Subtype.ext
  funext a
  exact prime_of_vanishing (E := GroupOf ρ U) (C := (p ρ U).ker) ℓ zero f.val f.property.1 f.property.2 g⁻¹ a

variable {ι I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {N : LocalGroups ι} [SecondCountableTopology N.H] {δ : R →* N.H}
    {V : OpenSubgroup N.H} {v : ι} {t : ℕ} [Fact t.Prime]

theorem central_dvd_at_split (dense : DenseRange δ)
    (central : ∀ (g : GroupOf δ V) (x : (p δ V).ker), q _ (g • x) = q _ x)
    (cp : IsCompact (V : Set N.H)) (odd : t ≠ 2) (e : GroupSp I ℚ_[t] ≃ₜ* N.G v)
    (W : OpenSubgroup N.H) (cw : IsCompact (W : Set N.H)) :
    letI := (N.factor v).normal
    let H := (N.factor v).incl.range
    let σ := (QuotientGroup.mk' H).comp δ
    Nat.card (Ab (congruence δ V cp).ker) ∣
      Nat.card (Ab (p σ (awayLevel W H)).ker) * (t - 1) := by
  have := (N.factor v).normal
  have := factor_closed (N.factor v) (N.inclusion v) (N.projection v)
  have : Group.IsPerfect (GroupSp I ℚ_[t]) := Sp.perfect
  have : Group.IsPerfect (N.G v) := Group.IsPerfect.ofSurjective
    (f := e.toMonoidHom) e.surjective
  have k : IsCompact (N.K v : Set (N.G v)) := isCompact_iff_compactSpace.mpr (N.compact v)
  have := k.locallyCompactSpace_of_mem_nhds_of_group ((N.K v).isOpen.mem_nhds (N.K v).one_mem)
  exact (dvd_of_central_abelianization dense central cp (N.factor v) (N.inclusion v) (N.projection v) W cw).trans
    (Nat.mul_dvd_mul dvd_rfl ((local_dvd e).trans (Sp.RankOne.local_symplectic_order I t odd)))

theorem PrimeInvariance.dvd_at_split (h : PrimeInvariance δ V)
    (cp : IsCompact (V : Set N.H)) (odd : t ≠ 2) (e : GroupSp I ℚ_[t] ≃ₜ* N.G v)
    (W : OpenSubgroup N.H) (cw : IsCompact (W : Set N.H)) :
    letI := (N.factor v).normal
    let H := (N.factor v).incl.range
    let σ := (QuotientGroup.mk' H).comp δ
    Nat.card (Ab (congruence δ V cp).ker) ∣
      Nat.card (Ab (p σ (awayLevel W H)).ker) * (t - 1) :=
  central_dvd_at_split h.dense (h.central cp) cp odd e W cw

omit [SecondCountableTopology N.H] in
theorem adelic_central_of_fields (dense : DenseRange δ)
    (perf : Dense (commutator N.H : Set N.H))
    (cp : IsCompact (V : Set N.H))
    (van : ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters δ V k) :
    ∀ (g : GroupOf δ V) (x : (p δ V).ker), q _ (g • x) = q _ x := by
  have := compact_kernel δ V cp
  have := open_basis (p δ V).ker
  obtain ⟨sur,op,_⟩ := properties δ V cp dense
  apply central_of_adelic (p δ V) sur op perf
  intro ℓ hp
  obtain ⟨k,_,_,zero⟩ := van ℓ hp
  exact prime_of_vanishing ℓ zero

theorem finite_of_adelic_invariance (dense : DenseRange δ)
    (perf : Dense (commutator N.H : Set N.H))
    (cp : IsCompact (V : Set N.H)) (odd : t ≠ 2) (e : GroupSp I ℚ_[t] ≃ₜ* N.G v)
    (fin : FiniteAbAway δ v)
    (van : ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters δ V k) : Finite (Ab (congruence δ V cp).ker) := by
  obtain ⟨W,cw,hf⟩ := fin
  have pos : 0 < t - 1 := Nat.sub_pos_of_lt (Fact.out : t.Prime).one_lt
  have central := adelic_central_of_fields dense perf cp van
  exact Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero
    (Nat.mul_pos Nat.card_pos pos).ne' (central_dvd_at_split dense central cp odd e W cw))

theorem PrimeInvariance.finite_at_split (h : PrimeInvariance δ V)
    (cp : IsCompact (V : Set N.H)) (odd : t ≠ 2) (e : GroupSp I ℚ_[t] ≃ₜ* N.G v)
    (fin : FiniteAbAway δ v) : Finite (Ab (congruence δ V cp).ker) := by
  obtain ⟨W,cw,hf⟩ := fin
  have pos : 0 < t - 1 := Nat.sub_pos_of_lt (Fact.out : t.Prime).one_lt
  exact Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero
    (Nat.mul_pos Nat.card_pos pos).ne' (h.dvd_at_split cp odd e W cw))

end
end ACSP.Arithmetic
