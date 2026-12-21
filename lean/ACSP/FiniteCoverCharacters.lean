import ACSP.LoopReconstruction
import ACSP.CompletionCriterion

/-! # Finite-cover comparison in degree one

The input at a complex basepoint is a dense homomorphism to the
geometric fundamental group which detects each finite quotient.
The coefficient field is finite and has the discrete topology. -/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
    {x y z : X}
local notation "Q" => Path.Homotopic.Quotient
open Path.Homotopic.Quotient
open Levels

structure CoverGroups (X : Type) [TopologicalSpace X] where
  π : X → Type
  [group : ∀ x, Group (π x)]
  [space : ∀ x, TopologicalSpace (π x)]
  [top : ∀ x, IsTopologicalGroup (π x)]
  [compact : ∀ x, CompactSpace (π x)]
  [haus : ∀ x, T2Space (π x)]
  [td : ∀ x, TotallyDisconnectedSpace (π x)]
  includeLoop : ∀ x, FundamentalGroup X x →* π x
  dense : ∀ x, DenseRange (includeLoop x)
  detect : ∀ x, Levels.detects (includeLoop x)

attribute [instance] CoverGroups.group CoverGroups.space CoverGroups.top
  CoverGroups.compact CoverGroups.haus CoverGroups.td

namespace CoverGroups
variable (P : CoverGroups X)

def characters (k : Type) [Field k] : Submodule k (∀ x, P.π x → k) where
  carrier := {φ | (∀ x, IsLocallyConstant (φ x)) ∧
    (∀ x g h, φ x (g*h) = φ x g + φ x h) ∧
    ∀ (x y : X) (s : Q x y) (p : Q y y),
      φ x (P.includeLoop x (s.trans (p.trans s.symm))) = φ y (P.includeLoop y p)}
  zero_mem' := ⟨fun _ => IsLocallyConstant.const _,fun _ _ _ => (zero_add _).symm,
    fun _ _ _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun x => (ha.1 x).add (hb.1 x),?_,?_⟩
    · intro x g h
      simp only [Pi.add_apply,ha.2.1,hb.2.1,add_add_add_comm]
    intro x y s p
    simp only [Pi.add_apply,ha.2.2,hb.2.2]
  smul_mem' := by
    intro r a ha
    refine ⟨fun x => (ha.1 x).comp (r • ·),?_,?_⟩
    · intro x g h
      simp only [Pi.smul_apply,ha.2.1,smul_add]
    intro x y s p
    simp only [Pi.smul_apply,ha.2.2]

def restrictLoops (k : Type) [Field k] : P.characters k →ₗ[k] loopCharacters X k where
  toFun φ := ⟨fun x p => φ.val x (P.includeLoop x p),by
    refine ⟨?_,φ.property.2.2⟩
    intro x p q
    change φ.val x (P.includeLoop x (FundamentalGroup.fromPath q * FundamentalGroup.fromPath p)) = _
    rw [map_mul,φ.property.2.1,add_comm]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unique_extension {φ ψ : P.characters k} (h : P.restrictLoops k φ = P.restrictLoops k ψ) :
    φ = ψ := by
  apply Subtype.ext
  funext x g
  apply sub_eq_zero.mp
  apply (P.dense x).induction_on (p := fun u => (φ.val x - ψ.val x) u = 0)
    g (((φ.property.1 x).sub (ψ.property.1 x)).isClosed_fiber 0)
  intro p
  exact sub_eq_zero.mpr (congrFun (congrFun (congrArg Subtype.val h) x) p)

variable [Finite k]

theorem extend_hom (x : X) (χ : FundamentalGroup X x →* Multiplicative k) :
    ∃ φ : P.π x →* Multiplicative k, IsLocallyConstant φ ∧
      ∀ p, φ (P.includeLoop x p) = χ p := by
  let _ : TopologicalSpace (Multiplicative k) := ⊥
  let _ : DiscreteTopology (Multiplicative k) := ⟨rfl⟩
  let e := completionEquiv (P.includeLoop x) (P.dense x) (P.detect x)
  let φ := (hatMap χ).comp e.symm.toMulEquiv.toMonoidHom
  have ct : Continuous φ := (hatMap_continuous χ).comp e.symm.continuous
  refine ⟨φ,(IsLocallyConstant.of_discrete id).comp_continuous ct,?_⟩
  intro p
  have eq : e (inclusion _ p) = P.includeLoop x p := hatMap_apply _ _
  change hatMap χ (e.symm (P.includeLoop x p)) = _
  rw [← eq,e.symm_apply_apply,hatMap_apply]

theorem restrict_onto : Function.Surjective (P.restrictLoops k) := by
  intro χ
  choose φ lc eq using fun x => P.extend_hom x (loopHom χ x)
  refine ⟨⟨fun x g => (φ x g).toAdd,fun x => (lc x).comp Multiplicative.toAdd,?_,?_⟩,?_⟩
  · intro x g h
    simp only [map_mul,toAdd_mul]
  · intro x y s p
    simp only [eq]
    exact χ.property.2 x y s p
  apply Subtype.ext
  funext x p
  exact congrArg Multiplicative.toAdd (eq x p)

def comparison (k : Type) [Field k] [Finite k] : H1 X k ≃ₗ[k] P.characters k :=
  (fundamentalCharacters X k).trans
    (LinearEquiv.ofBijective (P.restrictLoops k)
      ⟨fun _ _ => P.unique_extension,P.restrict_onto⟩).symm

end CoverGroups
end
end ACSP.Picard.Singular
