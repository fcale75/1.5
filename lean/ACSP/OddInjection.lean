import ACSP.OddWeil
import ACSP.AbelianCharacters

/-!
# One place at a time

The subgroup U₀ is supported at two. U is the product of U₀ with
the chosen compact subgroups away from two and the place of interest.
Thus restriction from U to U₀ gives the comparison of towers.
Only the values on the common spherical vector have to agree.
-/
namespace ACSP.OddTower
open Kernel Filter Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {E A k G Y : Type} [Group E] [Group A] [Field k] [TopologicalSpace E]
    [IsTopologicalGroup E] [Group G] [AddCommGroup Y] [Module k Y]
    {p : E →* A} {U U₀ : Subgroup A} {j : G →* A} {ω : G →* Y ≃ₗ[k] Y}
    {T : Y →ₗ[k] V (U.comap p) k}
    {P X : Type} [Field P] [AddCommGroup X] [Module P X]
    [TopologicalSpace X] [NeBot (𝓝[≠] (0 : X))] [CharP k 2] [Group.IsPerfect G]
    (M : Weil.Model P X ω) {φ : Y}

def deeper (p : E →* A) (k : Type) [Field k] (le : U₀ ≤ U) :
    V (U.comap p) k →ₗ[k] V (U₀.comap p) k :=
  let i := Subgroup.inclusion (Subgroup.comap_mono (f := p) le)
  { toFun f := ⟨f.val ∘ i,fun x y => by simp only [Function.comp_apply,map_mul,f.property.1],
      f.property.2.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

omit [IsTopologicalGroup E] in
/-- A square modulo the fixed factor suffices. Work directly in the
completion, in which there is no approximation error. -/
theorem detected {U₁ : Subgroup A} (le : U₀ ≤ U₁) (onto : Function.Surjective p)
    (χ : V (U₁.comap p) k) (r : U₁.comap p) (nz : χ.val r ≠ 0)
    (s : U₁) (square : p r.val * (s.val^2)⁻¹ ∈ U₀) : deeper p k le χ ≠ 0 := by
  obtain ⟨g,hg⟩ := onto s.val
  let a : U₁.comap p := ⟨g,Subgroup.mem_comap.mpr (hg.symm ▸ s.property)⟩
  let x : U₀.comap p := ⟨r.val * (g^2)⁻¹,by
    apply Subgroup.mem_comap.mpr
    rw [map_mul,map_inv,map_pow,hg]
    exact square⟩
  intro zero
  have eq : χ.val (r * (a^2)⁻¹) = 0 :=
    congrArg (fun w : V (U₀.comap p) k => w.val x) zero
  rw [χ.property.1,at_inv,pow_two,χ.property.1,CharTwo.add_self_eq_zero,neg_zero,add_zero] at eq
  exact nz eq

theorem inject [j.range.Normal] (onto : Function.Surjective p) (h : Compatible j ω T)
    (criterion : Centrality p.ker p j.range) (one : M.val φ 0 = 1) (even : ω M.J φ = φ)
    (le : U₀ ≤ U) {y : V (U₀.comap p) k}
    (ball : deeper p k le (T φ) = y) (survival : project (k := k) p U₀ y ≠ 0) :
    Function.Injective ((project p U).comp T) ∧
    Function.Injective ((restrict p U).comp T) ∧ Function.Injective T ∧
    Infinite (Ab p.ker) ∧ Infinite p.ker := by
  subst y
  have inj := h.injective M onto criterion one even survival
  have res : Function.Injective ((restrict p U).comp T) := fun _ _ e =>
    inj (congrArg (invariants E p.ker k).mkQ e)
  exact ⟨inj,res,fun _ _ e => res (congrArg (restrict (k := k) p U) e),
    infinite_ab _ res (M.infinite_dimensional one)⟩

/-- The auxiliary place can be discarded once the common spherical
class has been proved nonzero modulo invariant characters. -/
theorem auxiliary (onto : Function.Surjective p) (h : Compatible j ω T)
    (one : M.val φ 0 = 1) (y : Y) {U₁ : Subgroup A} (le : U ≤ U₁)
    (χ : V (U₁.comap p) k) (rep : deeper p k le χ = T (M.difference y))
    (r : U₁.comap p) (nz : χ.val r ≠ 0) (s : U₁) (square : p r.val * (s.val^2)⁻¹ ∈ U) :
    project (k := k) p U (T φ) ≠ 0 := by
  apply h.survives M onto one _ (M.difference.mem_range_self y)
  rw [← rep]
  exact detected le onto χ r nz s square

end
end ACSP.OddTower
