import ACSP.PlaneFullBlock
import ACSP.QuaternionicCofinite

/-! # ACSP after inversion for the binary group gives the stabilizer hypothesis -/
namespace ACSP.Arithmetic
open Topology Kernel
noncomputable section
section
variable {R S G A : Type} [Group R] [Group S] [Group G] [Group A]
    [TopologicalSpace G] [TopologicalSpace A] [IsTopologicalGroup G] [IsTopologicalGroup A]
    [T2Space G] [T2Space A] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace A]

omit [T2Space G] [T2Space A] in
theorem FiniteAbModulo.transport {ρ : R →* G} {σ : S →* A}
    {H : Subgroup G} {J : Subgroup A} [J.Normal]
    (cl : IsClosed (H : Set G)) (cl' : IsClosed (J : Set A))
    (α : R ≃* S) (e : G ≃ₜ* A) (eq : ∀ x, σ (α x) = e (ρ x))
    (part : ∀ x, x ∈ H ↔ e x ∈ J) (h : FiniteAbModulo ρ H) : FiniteAbModulo σ J := by
  obtain ⟨hn,U,cp,fin⟩ := h
  let f := e.toMulEquiv.toMonoidHom
  let V : OpenSubgroup A := {
    toSubgroup := U.toSubgroup.map f
    isOpen' := e.toHomeomorph.isOpenMap _ U.isOpen }
  have cv : IsCompact (V : Set A) := cp.image e.continuous
  have sub : H ≤ J.comap f := fun x hx => (part x).mp hx
  let η := QuotientGroup.map H J f sub
  have ct : Continuous η := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    ((show Continuous (QuotientGroup.mk' J) from QuotientGroup.continuous_mk).comp e.continuous)
  have inj : Function.Injective η := by
    apply (MonoidHom.ker_eq_bot_iff η).mp
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective H x
    exact (QuotientGroup.eq_one_iff g).mpr ((part g).mpr ((QuotientGroup.eq_one_iff (e g)).mp hx))
  have := away_disconnected U H cp
  have := away_disconnected V J cv
  have pre : ∀ g, g ∈ awayLevel U H ↔ η g ∈ awayLevel V J := by
    intro g
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨f x,⟨x,hx,rfl⟩,rfl⟩
    rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact ⟨x,hx,inj he⟩
  obtain ⟨k⟩ := kernel_of_level_preimage ((QuotientGroup.mk' H).comp ρ)
    ((QuotientGroup.mk' J).comp σ) (awayLevel U H) (awayLevel V J)
    (cp.image (show Continuous (QuotientGroup.mk' H) from QuotientGroup.continuous_mk))
    (cv.image (show Continuous (QuotientGroup.mk' J) from QuotientGroup.continuous_mk))
    α η ct inj (fun x => congrArg (QuotientGroup.mk' J) (eq x)) pre
  exact ⟨inferInstance,V,cv,Finite.of_injective (abEquiv k).symm (abEquiv k).symm.injective⟩

end

section
variable {ι R T : Type} [Group R] [Group T] {M N : LocalGroups ι}
    {ρ : R →* N.H} {S : Subgroup R} {δ : T →* M.H}
    (i : LocalGroups.Inclusion M N) (α : T ≃* S)
    (square : ∀ x, ρ (α x).val = i.hom (δ x)) (dense : DenseRange δ)

include square dense in
theorem finite_ab_subgroup_coordinates (v : ι) (h : FiniteAbAway δ v) :
    FiniteAbInSubgroup ρ S v := by
  obtain ⟨e,he⟩ := subgroup_coordinates i α square dense
  have := (N.factor v).normal.comap (adelic ρ S).subtype
  refine FiniteAbModulo.transport (H := (M.factor v).incl.range)
    (factor_closed _ (M.inclusion v) (M.projection v))
    ((factor_closed _ (N.inclusion v) (N.projection v)).preimage continuous_subtype_val)
    α e (fun x => Subtype.ext ((square x).trans (he _).symm)) ?_ ⟨(M.factor v).normal,h⟩
  intro g
  change _ ↔ (e g).val ∈ (N.factor v).incl.range
  rw [he]
  exact inclusion_supported i v g

end

open Topology Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}

namespace IsometryFactors
variable (T : IsometryFactors B d M) (std : T.standard)
local notation "S" => FiniteIsometries.factors B (firstTwo d)
local notation "s" => FiniteIsometries.standard B (firstTwo d)

set_option maxHeartbeats 950000 in
theorem finite_ab_stabilizer (dense : DenseRange ((S).diagonal s))
    (v : HeightOneSpectrum (𝓞 F)) (h : FiniteAbAway ((S).diagonal s) v) :
    FiniteAbInSubgroup (T.diagonal std) (B.stabilizer d) v := by
  obtain ⟨α,eq⟩ := binary_coordinates B d
  let R := T.relabel axes
  let r := T.relabel_standard axes std
  let i := (S).inclusion R (s) r
  refine finite_ab_subgroup_coordinates i α ?_ dense v h
  intro x
  rw [← T.relabel_diagonal axes std (α x).val,eq]
  exact ((S).diagonal_block R (s) r x).symm

end IsometryFactors

end
end ACSP.Arithmetic
