import ACSP.TraceBasis

/-!
# Reduction of the chosen integral representation

Continuity of the integral matrix entries gives local constancy
after reduction. Compactness then gives a finite image.
-/
namespace ACSP.ClassSet.TraceBasis
open Hecke Matrix OddDivision Filter Topology
noncomputable section
variable {A k G Q : Type} [Group A] [Group G] [TopologicalSpace G] [Field k]
    {Γ U : Subgroup A} {S : Q → Finset A} {frob : Q → G}
    (H : TraceBasis k Γ U S frob)

def residual (i : H.I) : G →* (Matrix (Fin 2) (Fin 2) k)ˣ :=
  (GeneralLinearGroup.map H.σ).comp (H.ρ i)

theorem residual_trace (i : H.I) (q : Q) :
    (H.residual i (frob q)).val.trace = H.σ (H.trace i q) := by
  simp [residual,trace,trace_fin_two]

theorem residual_det (i : H.I) (g : G) :
    (H.residual i g).val.det = H.σ (H.ρ i g).val.det := by
  simp [residual,det_fin_two]

variable [CharP k 2]

theorem residual_lc (i : H.I) : IsLocallyConstant (H.residual i) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have small : ∀ᶠ h in 𝓝 g, ∀ a b, (2:order H.K) ∣ (H.ρ i h).val a b - (H.ρ i g).val a b := by
    simp only [eventually_all]
    intro a b
    apply ((H.ct i a b).sub continuous_const).continuousAt.eventually
      ((open_multiples (two_ne_zero : (2:order H.K) ≠ 0)).eventually_mem _)
    simp
  filter_upwards [small] with h hh
  apply Units.ext
  ext a b
  change H.σ ((H.ρ i h).val a b) = H.σ ((H.ρ i g).val a b)
  obtain ⟨u,hu⟩ := hh a b
  rw [← sub_eq_zero,← map_sub,hu,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]

theorem residual_finite [CompactSpace G] (i : H.I) : Finite (H.residual i).range := by
  exact (H.residual_lc i).range_finite.to_subtype

end
end ACSP.ClassSet.TraceBasis
