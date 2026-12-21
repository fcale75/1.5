import ACSP.DescentClasses
import ACSP.ProductCosets

/-! # The tower of translation cocycles on the adelic cosets -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular DescentClasses
noncomputable section
variable {Γ R I k : Type} [Group Γ] [Group R] [Field k] {t : ℕ} [Fact t.Prime]
    {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
    {V W L : LocalLevel t I} {a b c : GroupAt ℚ_[t] I}
local notation "G" => GroupAt ℚ_[t] I

theorem move_act (h : V.allows W a) (γ : Γ) (z : Label δ τ U V) :
    move h (γ • z) = γ • move h z := by
  obtain ⟨r,g,rfl⟩ := label_rep z
  change label δ τ U W (δ γ*r) (τ γ*g*a) = label δ τ U W (δ γ*r) (τ γ*(g*a))
  rw [mul_assoc]

theorem move_comp (h : V.allows W a) (j : L.allows V b) (p : L.allows W c)
    (e : b*a = c) (z : Label δ τ U L) : move h (move j z) = move p z := by
  obtain ⟨r,g,rfl⟩ := label_rep z
  change label δ τ U W r (g*b*a) = label δ τ U W r (g*c)
  rw [mul_assoc,e]

theorem move_fix (h : V.allows V a) (ha : a ∈ V.group) (z : Label δ τ U V) :
    move h z = z := by
  obtain ⟨r,g,rfl⟩ := label_rep z
  have mem : ((1:R),a) ∈ U.prod V.group := ⟨U.one_mem,ha⟩
  have eq := QuotientGroup.mk_mul_of_mem (r,g) mem
  rw [Prod.mk_mul_mk,mul_one] at eq
  exact congrArg (fun y => (⟨y⟩ : Label δ τ U V)) eq

def descentTower (δ : Γ →* R) (τ : Γ →* G) (U : Subgroup R) (k : Type) [Field k] :
    LocalTower t I k (fun V => DescentClasses Γ (Label δ τ U V) k) where
  pull h := DescentClasses.pull (move h) k (move_act h)
  fix := by
    intro V a h ha x
    obtain ⟨z,rfl⟩ := onto x
    rw [pull_cls]
    congr 1
    apply Subtype.ext
    funext g w
    exact congrArg (z.val g) (move_fix h ha w)
  comp := by
    intro V W L a b c h j p e x
    obtain ⟨z,rfl⟩ := onto x
    rw [pull_cls,pull_cls,pull_cls]
    congr 1
    apply Subtype.ext
    funext g w
    exact congrArg (z.val g) (move_comp h j p e w)

end
end ACSP.Picard.Sim.Ball.DoubleCosets
