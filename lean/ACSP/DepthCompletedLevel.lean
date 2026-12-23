import ACSP.DepthLevelCommutant

/-! # Extending a character of a principal level and conjugating the extension -/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
namespace Tower
variable (D : Tower δ U I O)
local notation "Π" => Arithmetic.p δ U
local notation "E₀" => GroupOf δ U
variable {π : Pˣ} (mem : π.val ∈ O) (n : ℕ)
local notation "L" => subgroup I D.int (O.pow_mem mem n) (pow_ne_zero n π.ne_zero)
local notation "A₀" => D.atSubgroup (OpenSubgroup.toSubgroup (L))
local notation "H₀" => Subgroup.comap (Π) (A₀)
local notation "Γ₀" => D.gamma mem n

def evaluate (k : Type) [Field k] : V (H₀) k →ₗ[k] (Additive (Γ₀) →+ k) :=
  discrete (j δ U) (H₀) k

theorem eval_injective : Function.Injective (D.evaluate mem n k) :=
  discrete_injective (rational_dense δ (cosetAction δ U))
    ((D.level_open mem n).preimage (projection_continuous _ _))

theorem eval_surjective [TotallyDisconnectedSpace G] [Group.FG (Arithmetic.lattice δ U)]
    [CharP k 2] : Function.Surjective (D.evaluate mem n k) := by
  intro χ
  obtain ⟨f,e⟩ := extend_level_character (ρ := δ) D.compact (D.level_open mem n)
    (D.level_le mem n) (AddMonoidHom.toMultiplicativeRight χ)
  exact ⟨f,AddMonoidHom.ext fun x => e x.toMul⟩

variable (s : S) (pres : ∀ x : D.gamma mem n, s⁻¹ * x.val * s ∈ D.gamma mem n)
local notation "s₀" => j δ U s
local notation "z₀" => D.place.proj (δ s)

def backLevel (x : H₀) : H₀ :=
  ⟨(s₀)⁻¹ * x.val * (s₀),by
    change (Π) _ ∈ (A₀)
    rw [map_mul,map_mul,map_inv]
    exact D.stabilizes_level mem n s pres _ x.property⟩

def turnLevel (f : V (H₀) k) : V (H₀) k :=
  ⟨f.val ∘ D.backLevel mem n s pres,by
    intro x y
    have e : D.backLevel mem n s pres (x*y) =
        D.backLevel mem n s pres x * D.backLevel mem n s pres y := by
      apply Subtype.ext
      change (s₀)⁻¹ * (x.val*y.val) * (s₀) =
        ((s₀)⁻¹*x.val*(s₀))*((s₀)⁻¹*y.val*(s₀))
      group
    simp only [Function.comp_apply,e,f.property.1],
    f.property.2.comp_continuous
      ((continuous_const.mul continuous_subtype_val).mul continuous_const |>.subtype_mk _)⟩

theorem eval_turn (f : V (H₀) k) (x : Γ₀) :
    D.evaluate mem n k (D.turnLevel mem n s pres f) (.ofMul x) =
      D.evaluate mem n k f (.ofMul ⟨_,pres x⟩) := by
  change f.val (D.backLevel mem n s pres ⟨j δ U x.val,x.property⟩) =
    f.val ⟨j δ U (s⁻¹*x.val*s),pres x⟩
  apply congrArg f.val
  apply Subtype.ext
  change (s₀)⁻¹ * j δ U x.val * (s₀) = j δ U (s⁻¹*x.val*s)
  rw [map_mul,map_mul,map_inv]

end Tower
end
end ACSP.Sp.Parameter.Depth
