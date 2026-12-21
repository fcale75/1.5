import ACSP.EvaluationTransport

/-!
# Fixing all but one factor of the Weil action

Suppose the rational action on coherent classes intertwines the local
Weil action when the other components are integral. For each vector
the full stabilizer in the initial compact open is an admissible level.
-/
namespace ACSP.Inversion.Action
open Arithmetic Kernel OddTower
noncomputable section
variable {R G H k M Z Y : Type} [Group R] [Group G] [Group H] [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [Module k Y] {D : Evaluation k M Z} {A : Action D R}
    [TopologicalSpace G] [TopologicalSpace H] {ρ : R →* G} {U : OpenSubgroup G}
    {L : Subgroup G} {ι : H →* G} {ω : H →* Y ≃ₗ[k] Y} {F : Y →ₗ[k] Z}

structure Factor (A : Action D R) (ρ : R →* G) (U : OpenSubgroup G)
    (ι : H →* G) (ω : H →* Y ≃ₗ[k] Y) (F : Y →ₗ[k] Z) where
  π : G →* H
  cont : Continuous π
  right : ∀ h, π (ι h) = h
  commute : ∀ h g, π g = 1 → Commute (ι h) g
  smooth : ∀ y, IsLocallyConstant (fun h => ω h y)
  rational : ∀ a : R, (∃ h, (ι h)⁻¹ * ρ a ∈ U) →
    ∃ ha : a ∈ A.Δ, ∀ y, A.classes ⟨a,ha⟩ (F y) = F (ω (π (ρ a)) y)

namespace Factor
variable (B : A.Factor ρ U ι ω F)

def stabilizer (y : Y) : Subgroup G where
  carrier := {g | g ∈ U ∧ ω (B.π g) y = y}
  one_mem' := ⟨U.one_mem,by simp⟩
  mul_mem' := by
    rintro g h ⟨hg,a⟩ ⟨hh,b⟩
    exact ⟨U.mul_mem hg hh,by rw [map_mul,map_mul,LinearEquiv.mul_apply,b,a]⟩
  inv_mem' := by
    rintro g ⟨hg,a⟩
    refine ⟨U.inv_mem hg,?_⟩
    apply (ω (B.π g)).injective
    rw [map_inv,map_inv,← LinearEquiv.mul_apply,mul_inv_cancel,a]
    rfl

theorem level (y : Y) : A.Level ρ U (B.stabilizer y) (F y) := by
  have act (a : (B.stabilizer y).comap ρ) :=
    B.rational a.val ⟨1,by rw [map_one,inv_one,one_mul]; exact a.property.1⟩
  refine ⟨U.isOpen.inter (((B.smooth y).isOpen_fiber y).preimage B.cont),
    fun _ hg => hg.1,fun g hg => (act ⟨g,hg⟩).choose,fun a => ?_⟩
  exact ((act a).choose_spec y).trans (congrArg F a.property.2)

theorem contains (le : L ≤ U.toSubgroup) (ker : L ≤ B.π.ker) (y : Y) :
    L ≤ B.stabilizer y := by
  intro g hg
  exact ⟨le hg,by rw [MonoidHom.mem_ker.mp (ker hg),map_one]; rfl⟩

theorem transport (le : L ≤ U.toSubgroup) (ker : L ≤ B.π.ker) :
    A.Transport ρ U L ι ω F := by
  constructor
  · rintro _ ⟨a,rfl⟩ u hu
    exact B.commute a u (ker hu)
  intro y
  refine ⟨B.stabilizer y,B.contains le ker y,(B.level y).op,(B.level y).le,?_⟩
  intro h a m
  obtain ⟨ha,e⟩ := B.rational a ⟨h,m.1⟩
  refine ⟨ha,(e y).trans (congrArg F ?_)⟩
  have eq : B.π (ρ a) = h * B.π ((ι h)⁻¹ * ρ a) := by
    rw [map_mul,map_inv,B.right,mul_inv_cancel_left]
  rw [eq,map_mul,LinearEquiv.mul_apply,m.2]

end Factor
end
end ACSP.Inversion.Action
