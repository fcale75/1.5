import ACSP.LocalIntegralMap
import ACSP.LocalWeilArtin

/-! # Transport of wild inertia along an isomorphism with the p-adic field -/
namespace ACSP.LocalInertia
open Filter Topology FiniteIdeles IsUltrametricDist
noncomputable section
attribute [local instance] closureNorm ultra
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [ProperSpace K] {p : ℕ} [Fact p.Prime] (e : K ≃+* ℚ_[p])

def closureChart := IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure ℚ_[p]) e

omit [CompleteSpace K] [IsUltrametricDist K] [ProperSpace K] in
theorem closureChart_base (a : K) :
    closureChart e (algebraMap K (AlgebraicClosure K) a) =
      algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (e a) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _

def transport (g : Galois ℚ_[p]) : Galois K where
  __ := ((closureChart e).trans g.toRingEquiv).trans (closureChart e).symm
  commutes' a := by
    change (closureChart e).symm (g (closureChart e (algebraMap K (AlgebraicClosure K) a))) = _
    rw [closureChart_base,g.commutes,← closureChart_base,RingEquiv.symm_apply_apply]

theorem transport_wild (ct : Continuous e) {g : Galois ℚ_[p]} (hg : g ∈ wild ℚ_[p]) :
    transport e g ∈ wild K := by
  let j := (closureChart e).toRingHom
  have c : Continuous (j.comp (algebraMap K (AlgebraicClosure K))) := by
    have h : j.comp (algebraMap K (AlgebraicClosure K)) =
        (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp e.toRingHom :=
      RingHom.ext (closureChart_base e)
    rw [h]
    let _ : NormedAlgebra ℚ_[p] (AlgebraicClosure ℚ_[p]) := spectralNorm.normedAlgebra _ _
    exact (continuous_algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp ct
  intro x nx
  have pos := norm_pos_iff.mpr nx
  have nj := (map_ne_zero_iff j j.injective).mpr nx
  have eq : j (transport e g x) = g (j x) := (closureChart e).apply_symm_apply _
  rw [← div_lt_one pos,← norm_div]
  apply LocalIndex.reflect_small j c
  rw [map_div₀,map_sub,eq,norm_div,div_lt_one (norm_pos_iff.mpr nj)]
  exact hg _ nj

def wildUnit (g : Galois ℚ_[p]) : Kˣ :=
  Units.map e.symm.toMonoidHom (χUnits p g)⁻¹

omit [CompleteSpace K] [IsUltrametricDist K] [ProperSpace K] in
theorem wildUnit_step :
    ∃ g ∈ wild ℚ_[p], (wildUnit e g).val = 1 + (p : K) := by
  let a : ℤ_[p] := 1 + (p : ℤ_[p])
  have near : ‖a-1‖ < 1 := by
    rw [show a-1 = (p : ℤ_[p]) from add_sub_cancel_left _ _,PadicInt.norm_def,PadicInt.coe_natCast]
    exact Padic.norm_p_lt_one
  have unit : IsUnit a := by
    apply PadicInt.isUnit_iff.mpr
    rw [show a = a-1+1 from (sub_add_cancel _ _).symm,
      norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact near.ne),norm_one,max_eq_right near.le]
  obtain ⟨g,hg,eq⟩ := wild_units unit.unit (by rwa [IsUnit.unit_spec])
  refine ⟨g⁻¹,(wild _).inv_mem hg,?_⟩
  unfold wildUnit
  rw [map_inv (χUnits p),inv_inv]
  change e.symm ((χ p g).val : ℚ_[p]) = _
  rw [eq,IsUnit.unit_spec]
  simp [a]

end
end ACSP.LocalInertia
