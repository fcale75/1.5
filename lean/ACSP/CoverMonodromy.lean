import ACSP.CoverTower
import Mathlib.Algebra.Module.ZMod

/-! # From the classification of finite torsors to the ordinary comparison

Use a geometric cohomology group with its own pullbacks. Monodromy
is tested on loops at a set meeting every component. The comparison
and its naturality on arbitrary cohomology classes are conclusions. -/
namespace ACSP.Picard.Singular
open Path.Homotopic.Quotient
noncomputable section
variable {X k : Type} [TopologicalSpace X] [Field k]

theorem CoverGroups.ext_on_components (P : CoverGroups X) {s : Set X}
    (meet : ∀ x, ∃ y ∈ s, Joined y x) {φ ψ : P.characters k}
    (e : ∀ y ∈ s, ∀ p, φ.val y (P.includeLoop y p) = ψ.val y (P.includeLoop y p)) :
    φ = ψ := by
  apply P.unique_extension
  apply Subtype.ext
  funext x p
  obtain ⟨y,hy,⟨q⟩⟩ := meet x
  exact (φ.property.2.2 y x (Path.Homotopic.Quotient.mk q) p).symm.trans
    ((e y hy _).trans (ψ.property.2.2 y x (Path.Homotopic.Quotient.mk q) p))

end
end ACSP.Picard.Singular

namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular
noncomputable section
variable {I Γ R D : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    {ℓ t : ℕ} [Fact ℓ.Prime] [Fact t.Prime] [Fintype I]
    {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
    {Y : ℕ → Type} [∀ q, TopologicalSpace (Y q)]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module (ZMod ℓ) (B q)]
    (u : Uniformization δ τ U D Y) (P : ∀ q, CoverGroups (Y q))
    (T : PullSystem t I (ZMod ℓ) B)

structure CoverMonodromy where
  base : ∀ q, Set (Y q)
  meets : ∀ q x, ∃ y ∈ base q, Joined y x
  classify : ∀ q, B q ≃+ (P q).characters (ZMod ℓ)
  pull : ∀ {n q : ℕ} {a : GroupAt ℚ_[t] I} (h : Admits n q a)
    (v : B q) (x : Y n), x ∈ base n → ∀ p : FundamentalGroup (Y n) x,
      (classify n (T.pull h v)).val x ((P n).includeLoop x p) =
      (classify q v).val (u.changeLevel h x)
        ((P q).includeLoop _ (FundamentalGroup.map (u.changeLevel h) x p))

variable {u P T}

namespace CoverMonodromy
variable (M : CoverMonodromy u P T)

def linear (q : ℕ) : B q ≃ₗ[ZMod ℓ] (P q).characters (ZMod ℓ) :=
  { M.classify q with map_smul' := ZMod.map_smul (M.classify q) }

def compare (q : ℕ) : H1 (Y q) (ZMod ℓ) ≃ₗ[ZMod ℓ] B q :=
  ((P q).comparison (ZMod ℓ)).trans (M.linear q).symm

theorem natural {n q : ℕ} {a : GroupAt ℚ_[t] I} (h : Admits n q a)
    (v : H1 (Y q) (ZMod ℓ)) :
    M.compare n (pullback (u.changeLevel h) (ZMod ℓ) v) = T.pull h (M.compare q v) := by
  apply (M.linear n).injective
  rw [compare,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  apply (P n).ext_on_components (M.meets n)
  intro x hx p
  have eq := M.pull h (M.compare q v) x hx p
  change ((M.linear n) _).val _ _ = ((M.linear q) _).val _ _ at eq
  rw [compare,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] at eq
  rw [compare,LinearEquiv.trans_apply,eq,CoverGroups.on_loop,CoverGroups.on_loop,loops_natural]

def ordinary (fin : ∀ q, finiteComponentsFG (Y q)) :
    OrdinaryRealization δ τ U D (ZMod ℓ) where
  points := Y
  uniform := u
  degreeOne := B
  system := T
  finite q := by
    have := (P q).finite_characters (ZMod ℓ) (fin q)
    exact Finite.of_injective _ (M.classify q).injective
  comparison := M.compare
  natural := M.natural

end CoverMonodromy
end
end ACSP.Picard.Sim.Ball.DoubleCosets
