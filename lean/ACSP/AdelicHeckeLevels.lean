import ACSP.SpectralAdelic

/-! # Compact open levels and the two maps on complex points -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

structure CompactLevel (H : Type) [Group H] [TopologicalSpace H] where
  group : Subgroup H
  compact : IsCompact (group : Set H)
  opened : IsOpen (group : Set H)

def CompactLevel.permits (J K : CompactLevel H) (a : H) : Prop :=
  ∀ u ∈ J.group, a⁻¹ * u * a ∈ K.group

structure BettiTower (H : Type) [Group H] [TopologicalSpace H] where
  points : CompactLevel H → Type
  [top : ∀ K, TopologicalSpace (points K)]
  shift : ∀ (J K : CompactLevel H) (a : H), J.permits K a → C(points J,points K)

attribute [local instance] BettiTower.top

variable (e : H ≃ₜ* R × GroupAt ℚ_[t] I)

def levelAt (U : OpenSubgroup R) (cp : IsCompact (U : Set R)) (V : LocalLevel t I) :
    CompactLevel H where
  group := adelicLevel e U.toSubgroup V
  compact := e.toHomeomorph.isCompact_preimage.mpr (cp.prod V.property.2)
  opened := (U.isOpen.prod V.property.1).preimage e.continuous

def localElement : (G) →* H :=
  e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr R (G))

variable [IsTopologicalGroup H]

def CompactLevel.middle (K : CompactLevel H) (a : H) : CompactLevel H := by
  let J := K.group.comap (MulAut.conj a⁻¹).toMonoidHom
  have ct : Continuous (MulAut.conj a⁻¹ : H → H) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have op : IsOpen (J : Set H) := K.opened.preimage ct
  exact ⟨K.group ⊓ J,K.compact.inter_right (Subgroup.isClosed_of_isOpen J op),K.opened.inter op⟩

theorem CompactLevel.mem_middle (K : CompactLevel H) (a x : H) :
    x ∈ (K.middle a).group ↔ x ∈ K.group ∧ a⁻¹*x*a ∈ K.group := by
  change (x ∈ K.group ∧ a⁻¹*x*(a⁻¹)⁻¹ ∈ K.group) ↔ _
  rw [inv_inv]

theorem CompactLevel.forget (K : CompactLevel H) (a : H) : (K.middle a).permits K 1 := by
  intro u hu
  rw [inv_one,one_mul,mul_one]
  exact ((K.mem_middle a u).mp hu).1

theorem CompactLevel.translate (K : CompactLevel H) (a : H) : (K.middle a).permits K a :=
  fun u hu => ((K.mem_middle a u).mp hu).2

def BettiTower.left (T : BettiTower H) (K : CompactLevel H) (a : H) :
    C(T.points (K.middle a),T.points K) := T.shift _ _ 1 (K.forget a)

def BettiTower.right (T : BettiTower H) (K : CompactLevel H) (a : H) :
    C(T.points (K.middle a),T.points K) := T.shift _ _ a (K.translate a)

variable [Fintype I]

theorem middle_eq (U : OpenSubgroup R) (cp : IsCompact (U : Set R)) (q : ℕ) (a : G) :
    ((levelAt e U cp (LocalLevel.principal t I q)).middle (localElement e a)).group =
      adelicLevel e U.toSubgroup (intersection q a) := by
  ext x
  rw [CompactLevel.mem_middle,adelic_intersection]
  rfl

end
end ACSP.Picard.Sim.Ball.DoubleCosets

