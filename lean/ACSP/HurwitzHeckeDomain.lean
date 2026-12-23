import ACSP.HurwitzHeckeTransfer
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # The domain of a Hecke correspondence and its degree

Let L be the inverse image of a compact open V in the rational group S.
Pass to the quotient H of L by central signs. A rational correspondence
represented by b has domain the pullback of V ∩ b⁻¹ V b, modulo signs. -/
namespace ACSP.Hurwitz.Hecke
open Words
noncomputable section
variable {S L Y : Type} [Group S] [Group L] [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] {V : OpenSubgroup Y}
set_option maxHeartbeats 2000000

structure LatticeData (ρ : S →* Y) (V : OpenSubgroup Y) (L : Type) [Group L] where
  rational : L →* S
  injective : Function.Injective rational
  localMap : L →* V.toSubgroup
  agree : ∀ l, (localMap l).val = ρ (rational l)
  integral : ∀ x, ρ x ∈ V → ∃ l, rational l = x
  dense : DenseRange localMap
  compact : IsCompact (V : Set Y)
  project : L →* H
  onto : Function.Surjective project
  central : ∀ l, project l = 1 → ∀ b, Commute (rational l) b

def overlap (V : OpenSubgroup Y) (a : Y) : OpenSubgroup V.toSubgroup where
  toSubgroup := V.toSubgroup.comap ((MulAut.conj a).toMonoidHom.comp V.toSubgroup.subtype)
  isOpen' := V.isOpen.preimage (show Continuous (fun x : V.toSubgroup => a*x.val*a⁻¹)
    from (continuous_const.mul continuous_subtype_val).mul continuous_const)

namespace LatticeData
variable {ρ : S →* Y} (D : LatticeData ρ V L) (b : S)

def dom : Subgroup L := (overlap V (ρ b)).toSubgroup.comap D.localMap
def domain : Subgroup H := (D.dom b).map D.project

theorem member (l : L) : l ∈ D.dom b ↔ ρ (b * D.rational l * b⁻¹) ∈ V := by
  change ρ b * (D.localMap l).val * (ρ b)⁻¹ ∈ V ↔ _
  rw [D.agree,map_mul,map_mul,map_inv]

theorem signs : D.project.ker ≤ D.dom b := by
  intro l hl
  rw [D.member,(D.central l (MonoidHom.mem_ker.mp hl) b).eq.symm,mul_inv_cancel_right,← D.agree]
  exact (D.localMap l).property

theorem domain_iff (l : L) : D.project l ∈ D.domain b ↔ l ∈ D.dom b := by
  change l ∈ ((D.dom b).map D.project).comap D.project ↔ _
  rw [Subgroup.comap_map_eq,sup_of_le_left (D.signs b)]

theorem degree : (D.domain b).index = (overlap V (ρ b)).toSubgroup.index := by
  rw [domain,Subgroup.index_map_eq _ D.onto (D.signs b)]
  let J := (overlap V (ρ b)).toSubgroup
  let f : L ⧸ D.dom b → V.toSubgroup ⧸ J := Quotient.lift (s := QuotientGroup.leftRel (D.dom b))
    (fun l => (D.localMap l : V.toSubgroup ⧸ J))
    (fun x y h => QuotientGroup.eq.mpr (by rw [← map_inv,← map_mul];exact (QuotientGroup.leftRel_apply).mp h))
  have inj : Function.Injective f := by
    intro x y
    induction x using QuotientGroup.induction_on with | _ x =>
    induction y using QuotientGroup.induction_on with | _ y =>
    change (D.localMap x : V.toSubgroup ⧸ J) = D.localMap y → _
    rw [QuotientGroup.eq,QuotientGroup.eq,← map_inv,← map_mul]
    exact id
  have sur : Function.Surjective f := by
    intro y
    have : DiscreteTopology (V.toSubgroup ⧸ J) := QuotientGroup.discreteTopology (overlap V (ρ b)).isOpen
    obtain ⟨x,hx⟩ := D.dense.exists_mem_open
      ((isOpen_discrete {y}).preimage QuotientGroup.continuous_mk)
      (by obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y;exact ⟨a,rfl⟩)
    exact ⟨x,hx⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)

theorem finite : (D.domain b).FiniteIndex := by
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.mp D.compact
  rw [Subgroup.finiteIndex_iff,D.degree]
  let J := (overlap V (ρ b)).toSubgroup
  have : DiscreteTopology (V.toSubgroup ⧸ J) := QuotientGroup.discreteTopology (overlap V (ρ b)).isOpen
  have : Finite (V.toSubgroup ⧸ J) := finite_of_compact_of_discrete
  exact Nat.card_pos.ne'

end LatticeData
end
end ACSP.Hurwitz.Hecke
