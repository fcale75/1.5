import ACSP.DepthLevelAction

/-! # Removing the local component of a rational normalizer

If that component is in the principal subgroup, the correction
does not affect the given level. It makes the action commute
with the entire local symplectic group.
-/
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
variable (s : S) (pres : ∀ x : D.gamma mem n, s⁻¹ * x.val * s ∈ D.gamma mem n)
local notation "s₀" => j δ U s
local notation "z₀" => D.place.proj (δ s)
variable [T2Space G]
local notation "T₀" => D.turn mem n s pres k
local notation "ρ₀" => D.representation k

def corrected (k : Type) [Field k] : D.space k →ₗ[k] D.space k :=
  (D.turn mem n s pres k).comp ((D.representation k) (z₀)⁻¹).toLinearMap

set_option maxHeartbeats 1800000 in
theorem corrected_commute (g : GroupSp I P) (f : D.space k) :
    D.corrected mem n s pres k ((ρ₀) g f) = (ρ₀) g (D.corrected mem n s pres k f) := by
  change (T₀) ((ρ₀) (z₀)⁻¹ ((ρ₀) g f)) = (ρ₀) g ((T₀) ((ρ₀) (z₀)⁻¹ f))
  rw [D.turn_twist]
  have e : (z₀)⁻¹ * g = (z₀)⁻¹ * g * (z₀) * (z₀)⁻¹ := (mul_inv_cancel_right _ _).symm
  have a := congrArg (fun b => (ρ₀) b f) e
  simp only [map_mul,LinearEquiv.mul_apply] at a
  simp only [map_mul,LinearEquiv.mul_apply]
  exact congrArg (T₀) a

set_option maxHeartbeats 1600000 in
theorem corrected_fixed (small : Principal O (π.val^n) (z₀))
    {f : D.space k} (h : f ∈ fixedSpace O (π.val^n) (ρ₀)) :
    D.corrected mem n s pres k f = (T₀) f := by
  change (T₀) ((ρ₀) (z₀)⁻¹ f) = _
  exact congrArg (T₀) (h (z₀)⁻¹ ((L).inv_mem (show (z₀) ∈ (L) from small)))

end Tower
end
end ACSP.Sp.Parameter.Depth
