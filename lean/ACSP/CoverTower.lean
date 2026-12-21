import ACSP.LoopFiniteness
import ACSP.OrdinaryRealization

/-! # A tower described by its finite covers

Cohomology is computed by continuous characters at finite level.
Precomposition with the induced homomorphism on fundamental groups
gives the transition maps. Their identities follow on complex points. -/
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


variable (u : Uniformization δ τ U D Y) (P : ∀ q, CoverGroups (Y q))
    (F : Type) [Field F] [Finite F]

theorem change_fix {q : ℕ} {a : G} (h : Admits q q a) (ha : a ∈ fullLevel t I q) :
    u.changeLevel h = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨v,rfl⟩ := (u.identify q).surjective y
  have eq := translate_points u h
  rw [project_fix (V := K q) (a := a) h ha] at eq
  exact (u.identify q).symm.injective (DFunLike.congr_fun eq (u.identify q v))

theorem change_comp {q n m : ℕ} {a b c : G} (h : Admits n q a)
    (j : Admits m n b) (p : Admits m q c) (e : b*a = c) :
    (u.changeLevel h).comp (u.changeLevel j) = u.changeLevel p := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨v,rfl⟩ := (u.identify m).surjective y
  obtain ⟨r,g,x,rfl⟩ := point_rep v
  rw [ContinuousMap.comp_apply,u.on_points,u.on_points,u.on_points,mul_assoc,e]

def characterPull {q n : ℕ} {a : G} (h : Admits n q a) :
    (P q).characters F →ₗ[F] (P n).characters F :=
  ((P n).comparison F).toLinearMap.comp ((pullback (u.changeLevel h) F).comp
    ((P q).comparison F).symm.toLinearMap)

theorem characterPull_value {q n : ℕ} {a : G} (h : Admits n q a) (φ : (P q).characters F)
    (x : Y n) (g : (P n).π x) :
    (characterPull u P F h φ).val x g =
      φ.val (u.changeLevel h x) ((P n).induced (P q) (u.changeLevel h) x g) := by
  obtain ⟨v,rfl⟩ := ((P q).comparison F).surjective φ
  simp only [characterPull,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact CoverGroups.compare_pull _ _ _ _ _ _

def characterSystem : PullSystem t I F (fun q => (P q).characters F) where
  pull h := characterPull u P F h
  fix := by
    intro q a h ha x
    simp only [characterPull,LinearMap.comp_apply,LinearEquiv.coe_coe,change_fix u h ha,
      pull_identity,LinearEquiv.apply_symm_apply]
  comp := by
    intro q n m a b c h j p e x
    simp only [characterPull,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      pull_twice,change_comp u h j p e]

def realizationFromCovers (fin : ∀ q, finiteComponentsFG (Y q)) :
    OrdinaryRealization δ τ U D F where
  points := Y
  uniform := u
  degreeOne q := (P q).characters F
  system := characterSystem u P F
  finite q := (P q).finite_characters F (fin q)
  comparison q := (P q).comparison F
  natural := by
    intro n q a h x
    simp only [characterSystem,characterPull,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]

end
end ACSP.Picard.Sim.Ball.DoubleCosets
