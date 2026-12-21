import ACSP.SpectralMaximal
import ACSP.FiniteToralImage
import ACSP.TowerScalarComparison

/-! # The degree-one consequence of Hamann–Lee, Theorem 5.3

The input concerns localization at a maximal ideal on the geometric
tower. The discrete toral parameter has finite image. Degree zero in
the Weil group is inertia, so the detected wild element proves ramification.
-/
namespace ACSP.Picard.Sim.Ball.LocalTower
open LocalInertia
noncomputable section
variable {I F k : Type} [Field F] [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
attribute [local instance] SpectralData.ringZ
variable {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    (M : LocalTower t I k A) (P : SpectralData t I k)

/-- The external vanishing conclusion for ordinary cohomology in degree one.
The dimension of the surface is two. -/
def toralVanishing : Prop :=
  let _ : Module P.Z M.Limit := Module.compHom M.Limit (P.center.act M.rep M.smooth)
  ∀ φ : weil t →* GroupAt k I, IsLocallyConstant φ → (Set.range φ).Finite →
    semisimpleParameter φ → (∃ w : weil t, w.val.2 = 1 ∧ φ w ≠ 1) →
    (∃ η : Torus ℚ_[t] I →* kˣ, GenericRegular η ∧ φ = toralImage η) →
    ∀ m : Ideal P.Z, ∀ [_hm : m.IsMaximal], m = RingHom.ker (P.eval φ) →
      Subsingleton (LocalizedModule m.primeCompl M.Limit)

theorem toralVanishing.vanishes (F : Type) [Field F] [Finite F]
    [Algebra F k] [Algebra.IsAlgebraic F k] (h : M.toralVanishing P) : M.vanishes P := by
  let _ : Module P.Z M.Limit := Module.compHom M.Limit (P.center.act M.rep M.smooth)
  intro η gen wild
  let ev := P.eval (toralImage η)
  have : (RingHom.ker ev).IsMaximal := evaluation_maximal F ev
  have v := h (toralImage η) (toral_locally_constant gen.1) (finite_toral_image F gen.1)
    (toral_semisimple η) (toral_ramified wild) ⟨η,gen,rfl⟩ (RingHom.ker ev) rfl
  change Subsingleton (LocalizedModule (denominators ev) M.Limit)
  rw [spectral_denominators ev]
  exact v

variable [Algebra F k]
    {C D : LocalLevel t I → Type} [∀ U, AddCommGroup (C U)] [∀ U, Module F (C U)]
    [∀ U, AddCommGroup (D U)] [∀ U, Module F (D U)]
    {S : LocalTower t I F C} {T : LocalTower t I F D}

theorem comparison_vanishing [Finite F] [Algebra.IsAlgebraic F k]
    (f : FiniteComparison S.restriction T.restriction) (h : (T.extend k).toralVanishing P) :
    (S.extend k).vanishes P :=
  transfer_localization P (M := S.extend k) (N := T.extend k) (f.scalar k)
    (toralVanishing.vanishes _ P F h)

end
end ACSP.Picard.Sim.Ball.LocalTower
