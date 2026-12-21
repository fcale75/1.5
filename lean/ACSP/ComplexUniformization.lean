import ACSP.OrdinaryHeckeComparison

/-! # From complex points to the comparison at ordinary finite levels

The comparison of cohomology theories refers only to the complex
spaces and pullback by maps between them. The description on points
determines the direction of each translation on the double quotient. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular
open scoped TensorProduct
noncomputable section
variable {I Γ R D F : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    [Field F] {t : ℕ} [Fact t.Prime] [Fintype I]
    {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module F (B q)]
    {T : PullSystem t I F B} {Y : ℕ → Type} [∀ q, TopologicalSpace (Y q)]
local notation "K" => LocalLevel.principal t I
local notation "X" q => Space δ τ U D (K q)
local notation "G" => GroupAt ℚ_[t] I

structure Uniformization (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : Subgroup R)
    (D : Type) [TopologicalSpace D] [MulAction Γ D]
    (Y : ℕ → Type) [∀ q, TopologicalSpace (Y q)] where
  identify : ∀ q, Space δ τ U D (LocalLevel.principal t I q) ≃ₜ Y q
  changeLevel : ∀ {n q : ℕ} {a : GroupAt ℚ_[t] I}, Admits n q a → C(Y n,Y q)
  on_points : ∀ {n q : ℕ} {a : GroupAt ℚ_[t] I} (h : Admits n q a)
    (r : R) (g : GroupAt ℚ_[t] I) (x : D),
    changeLevel h (identify n (point r g x)) = identify q (point r (g*a) x)

variable (u : Uniformization δ τ U D Y)

def toPoints (q : ℕ) : C(X q,Y q) := ⟨u.identify q,(u.identify q).continuous⟩

def toQuotient (q : ℕ) : C(Y q,X q) := ⟨(u.identify q).symm,(u.identify q).symm.continuous⟩

theorem translate_points {n q : ℕ} {a : G} (h : Admits n q a) :
    (toQuotient u q).comp (u.changeLevel h) =
      (project (δ := δ) (τ := τ) (U := U) (D := D)
        (V := K n) (W := K q) (a := a) h).comp (toQuotient u n) := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (u.identify n).surjective y
  obtain ⟨r,g,x,rfl⟩ := point_rep x
  change (u.identify q).symm (u.changeLevel h (u.identify n (point r g x))) =
    project (V := K n) (W := K q) (a := a) h ((u.identify n).symm (u.identify n (point r g x)))
  rw [u.on_points,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  rfl

def changeSpace (F : Type) [Field F] (q : ℕ) : H1 (X q) F ≃ₗ[F] H1 (Y q) F where
  toLinearMap := pullback (toQuotient u q) F
  invFun := pullback (toPoints u q) F
  left_inv x := by
    change pullback (toPoints u q) F (pullback (toQuotient u q) F x) = x
    rw [pull_twice,show (toQuotient u q).comp (toPoints u q) =
      ContinuousMap.id _ from ContinuousMap.ext (u.identify q).symm_apply_apply,pull_identity]
  right_inv x := by
    change pullback (toQuotient u q) F (pullback (toPoints u q) F x) = x
    rw [pull_twice,show (toPoints u q).comp (toQuotient u q) =
      ContinuousMap.id _ from ContinuousMap.ext (u.identify q).apply_symm_apply,pull_identity]

variable (c : ∀ q, H1 (Y q) F ≃ₗ[F] B q)
    (natural : ∀ {n q : ℕ} {a : GroupAt ℚ_[t] I} (h : Admits n q a) (x : H1 (Y q) F),
      c n (pullback (u.changeLevel h) F x) = T.pull h (c q x))

def finiteMap : FiniteComparison (cohomology δ τ U D F).restriction T where
  map q _ := ((changeSpace u F q).trans (c q)).toLinearMap
  injective q _ := ((changeSpace u F q).trans (c q)).injective
  natural := by
    intro n q a h hn hq x
    change c n (pullback (toQuotient u n) F
      (pullback (project (V := K n) (W := K q) (a := a) h) F x)) =
      T.pull h (c q (pullback (toQuotient u q) F x))
    rw [← natural h,pull_twice,pull_twice,translate_points u h]

theorem finiteMap_onto (q : ℕ) :
    Function.Surjective ((finiteMap u c natural).map q (full_neat_pro q)) :=
  ((changeSpace u F q).trans (c q)).surjective

end
end ACSP.Picard.Sim.Ball.DoubleCosets
