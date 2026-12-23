import ACSP.DepthCompletedLevel

/-! # The action on a completed level agrees with the action on its restriction -/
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
variable [T2Space G]
local notation "ρ₀" => D.representation k
local notation "F₀" => fixedSpace O (π.val^n) (ρ₀)

def toLocal (k : Type) [Field k] : V (H₀) k →ₗ[k] D.space k :=
  let b := Arithmetic.pull k (D.identify (L).toSubgroup)
  let r := restriction (k := k) D.onto D.int (O.pow_mem mem n) (pow_ne_zero n π.ne_zero)
  (fixedSpace O (π.val^n) (D.representation k)).subtype.comp (r.comp b.toLinearMap)

theorem toLocal_fixed (f : V (H₀) k) : D.toLocal mem n k f ∈ (F₀) :=
  (restriction D.onto D.int (O.pow_mem mem n) (pow_ne_zero n π.ne_zero)
    (Arithmetic.pull k (D.identify (L).toSubgroup) f)).property

theorem toLocal_injective {r : ℕ} (unit : (r:k) ≠ 0)
    (lim : ∀ a : L, Filter.Tendsto (fun j : ℕ => a^(r^j)) Filter.atTop (nhds 1)) :
    Function.Injective (D.toLocal mem n k) := by
  let b := Arithmetic.pull k (D.identify (L).toSubgroup)
  have u := restriction_injective D.onto D.int (O.pow_mem mem n)
    (pow_ne_zero n π.ne_zero) D.projection.1 unit lim
  intro f h e
  exact b.injective (u (Subtype.ext e))

variable (s : S) (pres : ∀ x : D.gamma mem n, s⁻¹ * x.val * s ∈ D.gamma mem n)
local notation "s₀" => j δ U s
local notation "z₀" => D.place.proj (δ s)

theorem toLocal_turn (f : V (H₀) k) :
    D.toLocal mem n k (D.turnLevel mem n s pres f) =
      D.turn mem n s pres k (D.toLocal mem n k f) := by
  apply Subtype.ext
  funext y
  rfl

end Tower
end
end ACSP.Sp.Parameter.Depth
