import ACSP.QuadraticRootValue

/-! # If all norms have even valuation then inertia fixes the square root

Subtract a best approximation and divide by a scalar to get a unit.
If inertia interchanged the two conjugates, Frobenius would fix the
residue of this unit, giving a better approximation.
-/
namespace ACSP.QuadraticForms
noncomputable section
open LocalInertia LocalQuaternion IsUltrametricDist
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
local notation "ι" => algebraMap K Ω
variable {d : K} {y : AlgebraicClosure K}

theorem even_distance (sq : y^2 = (ι) d) (ns : ¬ IsSquare d)
    {g : G} (neg : g y = -y)
    (even : ∀ x : Kˣ, x ∈ binaryGroup d → SquareSize x.val) (a : K) :
    ∃ c : K, ‖c‖ = ‖y - (ι) a‖ := by
  have nz : a^2 - d*1^2 ≠ 0 := by
    simp only [one_pow,mul_one,sub_ne_zero]
    exact fun h => ns ((isSquare_iff_exists_sq _).mpr ⟨a,h.symm⟩)
  obtain ⟨c,hc⟩ := even (Units.mk0 _ nz) ((binary_mem _ _).mpr ⟨a,1,rfl⟩)
  have e := conjugate_norm sq neg a 1
  rw [map_one,mul_one,norm_sub_rev _ y] at e
  exact ⟨c,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hc.symm.trans e)⟩

theorem inertia_of_even [ProperSpace K] (sq : y^2 = (ι) d) (ns : ¬ IsSquare d)
    (φ : G) (res : ∀ x : Ω, ‖x‖ ≤ 1 → ‖φ x - x‖ < 1 → ∃ b : K, ‖x - (ι) b‖ < 1)
    (even : ∀ x : Kˣ, x ∈ binaryGroup d → SquareSize x.val) :
    ∀ g ∈ inertia K, g y = y := by
  intro g hg
  by_contra moved
  have neg := (conjugate_root sq g).resolve_left moved
  obtain ⟨a,ha⟩ := closest y
  let z := y - (ι) a
  have pos : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply moved
    rw [sub_eq_zero.mp h,g.commutes]
  obtain ⟨c,hc⟩ := even_distance sq ns neg even a
  let t := (ι) c
  have size : ‖t‖ = ‖z‖ := (norm_base c).trans hc
  have nz := norm_pos_iff.mp (size.symm ▸ pos : 0 < ‖t‖)
  have unit : ‖z/t‖ ≤ 1 := by rw [norm_div,size,div_self pos.ne']
  have near : ‖φ (z/t) - z/t‖ < 1 := by
    rcases conjugate_root sq φ with e|e
    · simp only [z,t,map_div₀,map_sub,φ.commutes,e,sub_self,norm_zero,zero_lt_one]
    have eq : φ (z/t) = g (z/t) := by
      simp only [z,t,map_div₀,map_sub,φ.commutes,g.commutes,e,neg]
    rw [eq]
    exact hg (z/t) unit
  obtain ⟨b,hb⟩ := res (z/t) unit near
  have improve : ‖z - t * (ι) b‖ < ‖z‖ := by
    have h := mul_lt_mul_of_pos_left hb (norm_pos_iff.mpr nz)
    rw [← norm_mul,mul_sub,mul_div_cancel₀ _ nz,mul_one,size] at h
    exact h
  have worse := ha (a + c*b)
  rw [map_add,map_mul,← sub_sub] at worse
  exact improve.not_ge worse

end
end ACSP.QuadraticForms
