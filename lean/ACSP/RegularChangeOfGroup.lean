import ACSP.RegularCoefficients

/-! # A regular change of representation gives polynomial coordinate changes over ℚ -/
namespace ACSP.Arithmetic.Principal
open Module MvPolynomial
noncomputable section
variable {F G I W V T : Type} [Field F] [NumberField F] [Group G]
    [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]
    [Fintype T] [DecidableEq T]
    (ρ : G → W ≃+ W) (b : W ≃+ (T → ℚ))

variable (σ : G → V ≃+ V) [DecidableEq I] (c : V ≃+ (I → ℚ))
    [FiniteDimensional F V]

theorem regular_change (h : coefficients F σ ≤ coefficients F ρ) :
    expressedBy (actionEntries ρ b) (actionEntries σ c) := by
  classical
  let d := Module.finBasis F V
  have one (a : Positions I) : ∃ p : MvPolynomial (Positions T) ℚ, ∀ g,
      actionEntries σ c g a = eval (actionEntries ρ b g) p := by
    let x := c.symm (Pi.single a.2.2 1)
    let y (g : G) := σ (if a.1 then g⁻¹ else g) x
    let l (i : Fin (finrank F V)) : F →+ ℚ :=
      (Pi.evalAddMonoidHom _ a.2.1).comp
        (c.toAddMonoidHom.comp ((LinearMap.id (R := F)).smulRight (d i)).toAddMonoidHom)
    have reg (i : Fin (finrank F V)) :
        rationalValuesOf (actionEntries ρ b) (fun g => d.coord i (y g)) :=
      coefficients_le ρ b (h (coefficient_mem σ a.1 x (d.coord i)))
    choose P hP using fun i => reg i (l i)
    refine ⟨∑ i, P i,fun g => ?_⟩
    change c (y g) a.2.1 = _
    conv_lhs => rw [← d.sum_repr (y g)]
    rw [map_sum,Finset.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => hP i g
  choose P hP using one
  exact ⟨P,fun g a => hP a g⟩

end
end ACSP.Arithmetic.Principal
