import ACSP.DepthLevelRestriction

/-! # Realizing discrete characters inside the local representation, equivariantly -/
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
variable [TotallyDisconnectedSpace G] [Group.FG (Arithmetic.lattice δ U)] [CharP k 2]

def liftCharacters (k : Type) [Field k] [CharP k 2] :
    (Additive (Γ₀) →+ k) ≃ₗ[k] V (H₀) k :=
  (LinearEquiv.ofBijective (D.evaluate mem n k)
    ⟨D.eval_injective mem n,D.eval_surjective mem n⟩).symm

omit [T2Space G] in
theorem eval_lift (f : Additive (Γ₀) →+ k) :
    D.evaluate mem n k (D.liftCharacters mem n k f) = f :=
  (D.liftCharacters mem n k).symm_apply_apply f

def realize (k : Type) [Field k] [CharP k 2] :
    (Additive (Γ₀) →+ k) →ₗ[k] D.space k :=
  (D.toLocal mem n k).comp (D.liftCharacters mem n k).toLinearMap

theorem realize_injective {r : ℕ} (unit : (r:k) ≠ 0)
    (small : ‖π.val‖ < 1) (dvd : (⟨π.val,mem⟩ : O) ∣ (r:O)) (pos : 0 < n) :
    Function.Injective (D.realize mem n k) := by
  have lim (a : L) : Filter.Tendsto (fun j : ℕ => a^(r^j)) Filter.atTop (nhds 1) := by
    cases n with
    | zero => exact (lt_irrefl 0 pos).elim
    | succ m =>
      rw [tendsto_subtype_rng]
      exact principal_limit D.int dvd small (g := a.val) (m := m) a.property
  exact (D.toLocal_injective mem n unit lim).comp (D.liftCharacters mem n k).injective

theorem realize_mem (f : Additive (Γ₀) →+ k) :
    D.realize mem n k f ∈ (F₀) := D.toLocal_fixed mem n _

variable (s : S) (pres : ∀ x : D.gamma mem n, s⁻¹ * x.val * s ∈ D.gamma mem n)
local notation "s₀" => j δ U s
local notation "z₀" => D.place.proj (δ s)

theorem realize_turn (f h : Additive (Γ₀) →+ k)
    (eq : ∀ x : Γ₀, h (.ofMul x) = f (.ofMul ⟨_,pres x⟩)) :
    D.realize mem n k h = D.turn mem n s pres k (D.realize mem n k f) := by
  have e : D.liftCharacters mem n k h =
      D.turnLevel mem n s pres (D.liftCharacters mem n k f) := by
    apply D.eval_injective mem n
    rw [D.eval_lift]
    apply AddMonoidHom.ext
    intro x
    change h (.ofMul x.toMul) = D.evaluate mem n k _ (.ofMul x.toMul)
    rw [D.eval_turn,D.eval_lift]
    exact eq _
  exact (congrArg (D.toLocal mem n k) e).trans (D.toLocal_turn mem n s pres _)

end Tower
end
end ACSP.Sp.Parameter.Depth
