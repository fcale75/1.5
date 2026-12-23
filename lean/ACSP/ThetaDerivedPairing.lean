import ACSP.ThetaReversePhase
import Mathlib.GroupTheory.Abelianization.Defs

/-! A symmetry of the two actions preserves the pairing up to a
character. A scalar in the derived group therefore has square one. -/
namespace ACSP.Theta
open Module
noncomputable section
variable {M k Y : Type} [AddCommGroup M] [Field k] [AddCommGroup Y] [Module k Y]
    {W : M → Y ≃ₗ[k] Y} {a : M → M → kˣ} {L : Set M} {φ : Y}

variable {B : M →+ M} {G : Type} [Group G]

theorem ReversePhase.derived (b : ReversePhase a L B) (w : Law a W)
    (sep : Separates a L) (h : Fixed L W φ) (nz : φ ≠ 0) (cy : Cyclic W φ)
    (T : G → Y ≃ₗ[k] Y) (unit : ∀ x, T 1 x = x)
    (mul : ∀ g g' x, T (g*g') x = T g (T g' x))
    (s : G → M → M) (comm : ∀ g m, s g (B m) = B (s g m))
    (cov : ∀ g m x, T g (W m x) = W (s g m) (T g x))
    {g : G} (hg : g ∈ commutator G) (z : k) (scale : T g φ = z • φ) :
    z ^ 2 = 1 := by
  obtain ⟨F, norm, int, uniq⟩ := b.pairing w sep h nz cy
  let r (u : G) := F (T u φ) (T u φ)
  have sim (u : G) (x y : Y) : F (T u x) (T u y) = r u * F x y := by
    let H := (T u).dualMap.toLinearMap.comp (F.comp (T u).toLinearMap)
    have hi : Intertwines W (transposeAlong W B) H := by
      intro m v
      apply LinearMap.ext
      intro t
      change F (T u (W m v)) (T u t) = F (T u v) (T u (W (B m) t))
      rw [cov,cov,comm,int]
      rfl
    change H x y = _
    rw [uniq H hi,LinearMap.smul_apply,LinearMap.smul_apply]
    rfl
  let μ : G →* k := {
    toFun := r
    map_one' := by unfold r; rw [unit,norm]
    map_mul' u v := by
      change F (T (u*v) φ) (T (u*v) φ) = r u * r v
      rw [mul,sim] }
  have e : μ.toHomUnits g = 1 :=
    Abelianization.commutator_subset_ker μ.toHomUnits hg
  have p : F (T g φ) (T g φ) = 1 := congrArg Units.val e
  rw [scale,map_smul,F.map_smul,LinearMap.smul_apply,norm,smul_eq_mul,smul_eq_mul,mul_one] at p
  exact (pow_two z).trans p

end
end ACSP.Theta
