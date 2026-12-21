import ACSP.NormOneFactors
import ACSP.GoodHeckePlaces
import ACSP.PrimeTopology

/-!
# A cocompact diagonal group and one split place

The full factor at p is noncompact and projects trivially to any
different place v. For each standard v the cocompact subgroup
argument therefore supplies the full factor at v.
-/
namespace ACSP.LocalGroups
open Detection NumberField IsDedekindDomain Matrix Sp.Line ClassSet FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {N : Norms (F := F) L}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

open Hermitian Filter
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

variable {K : Type} [NontriviallyNormedField K]
    {Γ H : Subgroup N.ν.ker} {v : HeightOneSpectrum (𝓞 F)}

theorem Split.unbounded_at (p : Split N K) (ne : v ≠ p.v)
    (contains : ∀ x, (N.part p.v).incl x ∈ H) (D : Set N.ν.ker) (cp : IsCompact D) :
    ∃ h ∈ H, N.coordinate v h = 1 ∧ h ∉ D := by
  obtain ⟨x,hx⟩ := axis_unbounded _ (cp.image p.special_proj)
  refine ⟨p.specialFactor.incl x,contains _,N.part_disjoint v ne _,?_⟩
  exact fun e => hx ⟨_,e,p.specialFactor.left x⟩

theorem Standard.full (M : Standard L v (N.n v))
    (cl : IsClosed (H : Set N.ν.ker)) (sub : Γ ≤ H) (cc : CompactClasses Γ)
    (inj : Function.Injective ((N.coordinate v).comp Γ.subtype))
    (dense : DenseRange ((N.coordinate v).comp Γ.subtype))
    (unbounded : ∀ D : Set N.ν.ker, IsCompact D → ∃ h ∈ H, N.coordinate v h = 1 ∧ h ∉ D) :
    ∀ x, (N.part v).incl x ∈ H := by
  let P := v.adicCompletion F
  let O := (v.adicCompletionIntegers F).toSubring
  let s : Split N P :=
    { v := v
      chart := M.chart
      field := RingEquiv.refl _
      det := fun g => (congrArg Units.val (M.det g)).trans (GeneralLinearGroup.val_det_apply g) }
  have : CompactSpace O := FiniteIdeles.local_compact v
  have op : IsOpen (O : Set P) := Valued.isOpen_integer _
  have mem (x : v.adicCompletion F) : x ∈ O ↔ ‖x‖ ≤ 1 := by
    change Valued.v x ≤ 1 ↔ _
    rw [Valued.toNormedField.norm_le_one_iff]
  have val (x : P) : x ∈ O ∨ x⁻¹ ∈ O := by
    rw [mem, mem, norm_inv]
    exact (le_total ‖x‖ 1).imp_right (fun e => inv_le_one_of_one_le₀ e)
  obtain ⟨a,pos,small⟩ := NormedField.exists_norm_lt_one P
  let u := Units.mk0 a (norm_pos_iff.mp pos)
  intro x
  obtain ⟨g,rfl⟩ := s.special.surjective x
  refine axis_full op val u small ((mem a).mpr small.le)
    s.specialFactor s.special_incl s.special_proj cl sub cc
    (s.special.symm.injective.comp inj)
    (s.special.symm.surjective.denseRange.comp dense s.special.symm.continuous) ?_ g
  intro D cp
  obtain ⟨h,hh,e,out⟩ := unbounded D cp
  refine ⟨h,hh,?_,out⟩
  change s.special.symm (N.coordinate v h) = 1
  rw [e,map_one]

theorem Split.almost_all (p : Split N K) (ord : N.StandardAlmostEverywhere)
    (cl : IsClosed (H : Set N.ν.ker)) (sub : Γ ≤ H) (cc : CompactClasses Γ)
    (inj : ∀ w, Function.Injective ((N.coordinate w).comp Γ.subtype))
    (dense : ∀ w, DenseRange ((N.coordinate w).comp Γ.subtype))
    (contains : ∀ x, (N.part p.v).incl x ∈ H) :
    ∀ᶠ w in cofinite, ∀ x, (N.part w).incl x ∈ H := by
  filter_upwards [ord,(Set.finite_singleton p.v).compl_mem_cofinite] with w hw ne
  exact hw.some.full cl sub cc (inj w) (dense w) (p.unbounded_at ne contains)

end
end ACSP.LocalGroups
