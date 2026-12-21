import ACSP.WeightProduct

/-! # Generation on the open set where both factorizations exist -/
namespace ACSP.Detection
open Module Filter Topology IsUltrametricDist
noncomputable section
variable {G K : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField K]
    {τ : Kˣ →* G}

namespace WeightGroups

variable {I V : Type} [NormedAddCommGroup V] [NormedSpace K V]

namespace Grading
variable (D : Grading τ I V)


variable [Fintype I]

def flags : Subgroup G where
  carrier := {g | ∀ n x, x ∈ D.fil n → D.act g x ∈ D.fil n}
  one_mem' := by intro n x hx; rw [map_one]; exact hx
  mul_mem' := by
    intro g h a b n x hx
    rw [map_mul,LinearEquiv.mul_apply]
    exact a n _ (b n _ hx)
  inv_mem' := by
    let := Module.Finite.of_basis D.b
    intro g a n x hx
    have le : (D.fil n).map (D.act g).toLinearMap ≤ D.fil n := by
      rintro _ ⟨y,hy,rfl⟩
      exact a n y hy
    have eq := Submodule.eq_of_le_of_finrank_eq le ((D.act g).finrank_map_eq (D.fil n))
    obtain ⟨y,hy,e⟩ := Submodule.mem_map.mp (eq.symm ▸ hx :
      x ∈ (D.fil n).map (D.act g).toLinearMap)
    rw [← e,map_inv]
    change (D.act g).symm (D.act g y) ∈ D.fil n
    rwa [LinearEquiv.symm_apply_apply]

omit [Fintype I] in
theorem double_fil (n : ℤ) : D.opposite.opposite.fil n = D.fil n := by
  ext x
  simp only [mem_fil,opposite,neg_neg]
  rfl

theorem commutes {g : G} (a : g ∈ D.flags) (b : g ∈ D.opposite.flags) (u : Kˣ) :
    Commute (τ u) g := by
  apply D.inj
  rw [map_mul,map_mul]
  apply LinearEquiv.ext
  suffices h : ((D.act (τ u) * D.act g).toLinearMap) =
      (D.act g * D.act (τ u)).toLinearMap from LinearMap.congr_fun h
  apply D.b.ext
  intro i
  change D.act (τ u) (D.act g (D.b i)) = D.act g (D.act (τ u) (D.b i))
  rw [D.eigen,map_smul]
  apply D.b.ext_elem
  intro j
  change D.coord j _ = D.coord j _
  rw [D.diagonal,map_smul,smul_eq_mul]
  rcases lt_trichotomy (D.w i) (D.w j) with l|e|r
  · rw [a _ _ (D.basis_mem i) j l,mul_zero,mul_zero]
  · rw [e]
  have zero : D.coord j (D.act g (D.b i)) = 0 :=
    b _ _ (D.opposite.basis_mem i) j (neg_lt_neg r)
  rw [zero,mul_zero,mul_zero]

theorem good_mem [IsUltrametricDist K] {g : G}
    (h : D.Good g) (k : D.opposite.Good g⁻¹) : g ∈ generated τ := by
  obtain ⟨a,ha,f,f'⟩ := D.factors h
  obtain ⟨b,hb,e,e'⟩ := D.opposite.factors k
  have low : g⁻¹*b ∈ D.flags := by
    intro n x hx
    rw [← D.double_fil] at hx ⊢
    exact e' n _ hx
  have c : b⁻¹ * (g*a) ∈ D.flags := by
    rw [show b⁻¹ * (g*a) = (g⁻¹*b)⁻¹*a by group]
    exact D.flags.mul_mem (D.flags.inv_mem low) f
  have c' : b⁻¹ * (g*a) ∈ D.opposite.flags :=
    D.opposite.flags.mul_mem (D.opposite.flags.inv_mem e) f'
  have mid := centralizes τ (D.commutes c c')
  have mem := (generated τ).mul_mem ((generated τ).mul_mem (reverse_le τ hb) mid)
    ((generated τ).inv_mem ha)
  rwa [mul_inv_cancel_left,mul_inv_cancel_right] at mem

end Grading
end WeightGroups
end
end ACSP.Detection
