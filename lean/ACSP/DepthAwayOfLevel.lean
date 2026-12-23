import ACSP.HurwitzReverseScale

/-! # Checking an away condition on rational elements at one finite depth -/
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

variable (r : S ≃* S) (a : G ≃ₜ* G) (square : ∀ x, δ (r x) = a (δ x))
    (pres : ∀ x ∈ D.gamma mem n, δ (r x) ∈ D.B)

include square pres in
theorem away_of_level (local_image : ∀ x, a (D.place.incl x) ∈ D.B)
    (g : G) (hg : g ∈ D.B) : a g ∈ D.B := by
  let B : OpenSubgroup G := ⟨A₀,D.level_open mem n⟩
  let f : B.toSubgroup → G := fun b => a b.val
  have c : Continuous f := a.continuous.comp continuous_subtype_val
  have h : Set.range (atLevel δ B.toSubgroup) ⊆ f ⁻¹' (D.B : Set G) := by
    rintro _ ⟨x,rfl⟩
    change a (δ x.val) ∈ D.B
    rw [← square]
    exact pres x.val x.property
  let t := D.place.incl (D.place.proj g)
  have u : g * t⁻¹ ∈ B := by
    refine ⟨D.B.mul_mem hg (D.B.inv_mem (D.whole _)),?_⟩
    change D.place.proj (g * (D.place.incl (D.place.proj g))⁻¹) ∈ (L)
    rw [map_mul,map_inv,D.place.left,mul_inv_cancel]
    exact (L).one_mem
  have v : a (g * t⁻¹) ∈ D.B := closure_minimal h (D.B.isClosed.preimage c)
    (dense_atLevel D.dense B.isOpen ⟨_,u⟩)
  have w := D.B.mul_mem v (local_image (D.place.proj g))
  change a (g * t⁻¹) * a t ∈ D.B at w
  rwa [← map_mul,inv_mul_cancel_right] at w

end Tower
end
end ACSP.Sp.Parameter.Depth
