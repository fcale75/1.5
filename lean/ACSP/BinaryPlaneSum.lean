import ACSP.QuaternaryEverywhere
import ACSP.LocalNormKernel

/-! # Representing a scalar by a sum of two binary norm forms

At a finite place either every value of the first norm is a value of
the second, or the sum is isotropic. In the first case use the reduced
norm of a quaternion algebra. In the second case the form contains a
hyperbolic plane. -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum FiniteIdeles LocalGroups TwoLines Hecke
attribute [local instance] Hermitian.PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "ι" => algebraMap F (v.adicCompletion F)

theorem norm_coset {c : F} (nc : c ≠ 0) (x y : (v.adicCompletion F)ˣ)
    (hx : x ∉ binaryGroup (ι c)) (hy : y ∉ binaryGroup (ι c)) :
    x*y ∈ binaryGroup (ι c) := by
  have ns : ¬ IsSquare c := fun h => hx ((binary_mem _ _).mpr
    (hyperbolic_binary ((map_ne_zero _).mpr nc) (h.map _) _))
  obtain ⟨χ,_,ne,ker⟩ := norm_character ns
  rw [← local_norm_kernel ns ker ne] at hx hy ⊢
  rw [map_mul,map_mul]
  exact (show ∀ a b : C2, a ≠ 1 → b ≠ 1 → a*b = 1 by decide) _ _ hx hy

variable {L : Type} [Field L] [CharZero L]

omit [CharZero L] in
theorem binary_transfer {a c : L} (le : binaryGroup a ≤ binaryGroup c) (x y : L) :
    ∃ z w : L, z^2 - c*w^2 = x^2 - a*y^2 := by
  by_cases h : x^2 - a*y^2 = 0
  · exact ⟨0,0,by simp [h]⟩
  exact (binary_mem c (Units.mk0 _ h)).mp (le ((binary_mem _ _).mpr ⟨x,y,rfl⟩))

theorem binary_hyperbolic {a b c : L} (nb : b ≠ 0)
    (u : Lˣ) (hu : u ∈ binaryGroup a)
    (hv : u * Units.mk0 (-b⁻¹) (neg_ne_zero.mpr (inv_ne_zero nb)) ∈ binaryGroup c)
    (t : L) : Four 1 (-a) b (-(b*c)) t := by
  obtain ⟨x,y,h⟩ := (binary_mem _ _).mp hu
  obtain ⟨z,w,g⟩ := (binary_mem _ _).mp hv
  change z^2 - c*w^2 = u.val * -b⁻¹ at g
  have eq : b*(z^2-c*w^2) = -u.val := by rw [g]; field_simp
  let r := (t/u.val+1)/2
  let s := (t/u.val-1)/2
  refine ⟨x*r,y*r,z*s,w*s,?_⟩
  calc
    _ = u.val*(r^2-s^2) := by linear_combination r^2*h + s^2*eq
    _ = t := by unfold r s; field_simp; ring

theorem local_binary_sum {a b : K} {c : F} (na : a ≠ 0) (nb : b ≠ 0)
    (nc : c ≠ 0) (t : K) : Four 1 (-a) b (-(b*ι c)) t := by
  by_cases nt : t = 0
  · exact ⟨0,0,0,0,by simp [nt]⟩
  by_cases le : binaryGroup a ≤ binaryGroup (ι c)
  · obtain ⟨x,y,z,w,h⟩ := LocalQuaternion.finite_norm v na (neg_ne_zero.mpr nb) nt
    obtain ⟨u,r,e⟩ := binary_transfer le z w
    exact ⟨x,y,u,r,by linear_combination h + b*e⟩
  obtain ⟨u,hu,nu⟩ := Set.not_subset.mp le
  let d := Units.mk0 (-b⁻¹) (neg_ne_zero.mpr (inv_ne_zero nb))
  by_cases m : d ∈ binaryGroup (ι c)
  · exact binary_hyperbolic nb 1 (Subgroup.one_mem _) (by rw [one_mul]; exact m) _
  exact binary_hyperbolic nb u hu (norm_coset v nc u d nu m) _

end
end ACSP.QuadraticForms
