import ACSP.TrivialLocalUnits
import ACSP.InertiaDescent

/-! # The valuation of a binary norm and the action on a square root -/
namespace ACSP.QuadraticForms
noncomputable section
open LocalInertia LocalQuaternion IsUltrametricDist
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
local notation "ι" => algebraMap K Ω
variable {d : K} {y : AlgebraicClosure K}

theorem conjugate_root (sq : y^2 = (ι) d) (g : G) :
    g y = y ∨ g y = -y := by
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [← map_pow,sq,g.commutes]

theorem negative_conjugate [CharZero K] (sq : y^2 = (ι) d) (ns : ¬ IsSquare d) :
    ∃ g : G, g y = -y := by
  by_contra! h
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr
    (fun g => (conjugate_root sq g).resolve_right (h g))
  apply ns
  apply (isSquare_iff_exists_sq _).mpr
  exact ⟨a,(ι).injective (by rw [map_pow,ha,sq])⟩

theorem conjugate_norm (sq : y^2 = (ι) d) {g : G} (neg : g y = -y) (a b : K) :
    ‖a^2-d*b^2‖ = ‖(ι) a - y*(ι) b‖^2 := by
  have eq : (ι) (a^2-d*b^2) = ((ι) a-y*(ι) b) * g ((ι) a-y*(ι) b) := by
    rw [map_sub,map_pow,map_mul,map_pow,← sq,map_sub,g.commutes,map_mul,neg,g.commutes]
    ring
  rw [← norm_base,eq,norm_mul,norm_act,pow_two]

theorem even_of_inertia [CharZero K] (sq : y^2 = (ι) d) (ns : ¬ IsSquare d)
    (fixed : ∀ g ∈ inertia K, g y = y) (x : Kˣ) (h : x ∈ binaryGroup d) :
    SquareSize x.val := by
  obtain ⟨g,neg⟩ := negative_conjugate sq ns
  obtain ⟨a,b,e⟩ := (binary_mem _ _).mp h
  obtain ⟨c,hc⟩ := LocalInertia.value ((ι) a - y*(ι) b)
    (fun t ht => by rw [map_sub,t.commutes,map_mul,fixed t ht,t.commutes])
  exact ⟨c,by rw [← e,conjugate_norm sq neg,hc]⟩

end
end ACSP.QuadraticForms
