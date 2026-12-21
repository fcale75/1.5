import ACSP.PrincipalSeriesSupport

/-! # Using the same geometric vanishing statement in either reciprocity convention -/
namespace ACSP.Picard.Sim.Ball.LocalTower
open LocalInertia
noncomputable section
variable {I F k : Type} [Field F] [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
attribute [local instance] InductionSupport.ringZ InductionSupport.algZ
variable {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    (M : LocalTower t I k A) (P : InductionSupport t I k)

/-- The external vanishing conclusion for ordinary cohomology in degree one.
The dimension of the surface is two. -/
def supportVanishing : Prop :=
  let _ : Module P.Z M.Limit := Module.compHom M.Limit (P.center.act M.rep M.smooth)
  ∀ φ : weil t →* GroupAt k I, IsLocallyConstant φ → (Set.range φ).Finite →
    semisimpleParameter φ → (∃ w : weil t, w.val.2 = 1 ∧ φ w ≠ 1) →
    (∃ η : Torus ℚ_[t] I →* kˣ, GenericRegular η ∧ φ = toralImage η) →
    ∀ m : Ideal P.Z, ∀ [_hm : m.IsMaximal], m = RingHom.ker (P.eval φ).toRingHom →
      Subsingleton (LocalizedModule m.primeCompl M.Limit)

theorem supportVanishing.vanishes [IsAlgClosed k] (F : Type) [Field F] [Finite F]
    [Algebra F k] [Algebra.IsAlgebraic F k] (ne : (t:k) ≠ 0)
    (h : M.supportVanishing P) : M.vanishes (P.spectral ne) := by
  let _ : Module P.Z M.Limit := Module.compHom M.Limit (P.center.act M.rep M.smooth)
  intro η gen wild
  obtain ⟨ξ,hξ,wξ,e⟩ := P.change η gen wild
  let ev := (P.eval (toralImage ξ)).toRingHom
  have : (RingHom.ker ev).IsMaximal := evaluation_maximal F ev
  have v := h (toralImage ξ) (toral_locally_constant hξ.1) (finite_toral_image F hξ.1)
    (toral_semisimple ξ) (toral_ramified wξ) ⟨ξ,hξ,rfl⟩ (RingHom.ker ev) rfl
  change Subsingleton (LocalizedModule (denominators (P.value (toralImage η))) M.Limit)
  rw [show P.value (toralImage η) = ev by unfold InductionSupport.value; rw [e],spectral_denominators ev]
  exact v

end
end ACSP.Picard.Sim.Ball.LocalTower
