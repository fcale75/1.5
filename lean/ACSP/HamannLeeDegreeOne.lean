import ACSP.PicardWeylRegular
import ACSP.ContinuousRootCohomology
import ACSP.GeometricSpectralVanishing
import ACSP.SpectralMaximal

/-! # Degree one in Hamann–Lee, Theorem 5.3

Use the first assertion, for ordinary cohomology over all levels at p.
We use only ramified toral parameters. The conditions below are on the
permutation Weyl group, the continuous cohomology of each coordinate
ratio, and the actual maximal ideal of the spectral centre. -/
namespace ACSP.Picard.Sim.Ball
open Singular Filter CosetInduction LocalInertia Weil Generation ClassSet
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : LocalLevel t I → Type} [∀ U, AddCommGroup (B U)] [∀ U, Module k (B U)]
    {T : LocalTower t I k B} (P : GeometricSpectralAction t I k)
attribute [local instance] GeometricSpectralAction.ringZ

def LocalTower.ramifiedVanishing (T : LocalTower t I k B)
    (P : GeometricSpectralAction t I k) : Prop :=
  letI := Module.compHom T.Limit (P.center.act T.rep T.smooth)
  ∀ (χ : Torus ℚ_[t] I →* kˣ) (lc : IsLocallyConstant χ),
    let φ := torusParameter χ⁻¹
    IsLocallyConstant φ → semisimpleParameter (Sim.diag.comp φ) →
    (∃ w : weil t, w.val.2 = 1 ∧ φ w ≠ 1) →
    trivialWeylStabilizer χ →
    (∀ (i : I) (r j : Fin 3), r ≠ j → Wild.continuousExact ((ratio i r j).comp φ)) →
    ∀ m : Ideal P.Z, ∀ [_hm : m.IsMaximal], m = RingHom.ker (P.value χ lc) →
      Subsingleton (LocalizedModule m.primeCompl T.Limit)

variable (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k] [Infinite k]

include F in
theorem LocalTower.ramifiedVanishing.zero (h : T.ramifiedVanishing P) :
    T.geometricZero P := by
  intro χ lc reg gen ss _ ram
  let _ := Module.compHom T.Limit (P.center.act T.rep T.smooth)
  obtain ⟨w,d,nz⟩ := ram
  have nr : torusParameter χ⁻¹ w ≠ 1 := by
    intro e
    apply nz
    rw [toralImage,MonoidHom.comp_apply,e,map_one]
  have max : (RingHom.ker (P.value χ lc)).IsMaximal := evaluation_maximal F _
  have v := h χ lc (torusParameter_smooth lc.inv) ss ⟨w,d,nr⟩ reg.weyl
    (generic_all_ratios gen) (RingHom.ker (P.value χ lc)) rfl
  unfold LocalizationAt
  rw [spectral_denominators]
  exact v

end
end ACSP.Picard.Sim.Ball
