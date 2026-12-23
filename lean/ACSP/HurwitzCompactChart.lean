import ACSP.HurwitzBoxPair
import ACSP.HurwitzFieldChart

/-! # The compact factor at an odd prime in integral coordinates -/
namespace ACSP.Hurwitz.Integral
open Matrix Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "J₆" => Fin 3 ⊕ Fin 3
open Sp
variable {ι : Type} {L : LocalGroups ι} (S : LocalGroups.Box L)
    (i : L.Place (GroupSp (Fin 3) ℚ_[p]))

def StandardAt : Prop :=
  ∀ x, i.chart x ∈ S.U i.v ↔ ∀ a b, ‖x.val a b‖ ≤ 1

variable (h : StandardAt S i)

def atPrime (h : StandardAt S i) : CompactSp p →* (S.U i.v).toSubgroup :=
  (i.chart.toMulEquiv.toMonoidHom.comp (embed p)).codRestrict (S.U i.v).toSubgroup
    fun g => (h _).mpr ((range_embed _).mp ⟨g,rfl⟩)

theorem bijective_atPrime : Function.Bijective (atPrime S i h) := by
  constructor
  · intro x y e
    exact injective_embed p (i.chart.injective (congrArg Subtype.val e))
  intro y
  have b : i.chart.symm y.val ∈ (embed p).range := by
    rw [range_embed,← h,i.chart.apply_symm_apply]
    exact y.property
  obtain ⟨x,hx⟩ := b
  exact ⟨x,Subtype.ext ((congrArg i.chart hx).trans (i.chart.apply_symm_apply _))⟩

def compactChart (h : StandardAt S i) : CompactSp p ≃ₜ* (S.U i.v).toSubgroup :=
  have : CompactSpace (CompactSp p) := compact p
  let b := MulEquiv.ofBijective (atPrime S i h) (bijective_atPrime S i h)
  have ct : Continuous b.toEquiv :=
    (i.chart.continuous.comp (continuous_embed p)).subtype_mk _
  ⟨b,ct,ct.homeoOfEquivCompactToT2.continuous_invFun⟩

def coordinates (h : StandardAt S i) :
    S.level.toSubgroup ≃ₜ* CompactSp p × S.rest i.v :=
  S.pair i.v (compactChart S i h)

theorem coordinates_first (x : S.level.toSubgroup) :
    i.chart (embed p (coordinates S i h x).1) = x.val i.v :=
  S.pair_first i.v (compactChart S i h) x

theorem coordinates_other (x : S.level.toSubgroup) {w : ι} (ne : w ≠ i.v) :
    (coordinates S i h x).2.val.val w = x.val w :=
  S.pair_rest i.v (compactChart S i h) x ne

theorem coordinates_pure (x : S.level.toSubgroup) (g : CompactSp p)
    (eq : coordinates S i h x = (g,1)) : x.val = i.factor.incl (embed p g) :=
  S.pair_pure i.v (compactChart S i h) x g eq

end
end ACSP.Hurwitz.Integral
