import ACSP.BallConjugation
import ACSP.SimilitudeCosets

/-!
# Transporting spectral vanishing through a change of basis

The spectral center is natural for the pullback on cocycles.
An injection on the fixed vectors suffices to transport vanishing
of a localization at the same character of the center.
-/
namespace ACSP.Picard.Sim
open Filter
noncomputable section
variable {I V V' W Z k : Type} [Group W] [TopologicalSpace W] [Field k] [CommRing Z]
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {t : ℕ} [Fact t.Prime] {N : Subgroup W}
local notation "G" => GroupAt ℚ_[t] I

omit [Module k V] [Module k V'] in
theorem localized_injection [Module Z V] [Module Z V'] (θ : Z →+* k)
    (f : V' →ₗ[Z] V) (inj : Function.Injective f)
    (zero : Subsingleton (LocalizationAt θ V)) : Subsingleton (LocalizationAt θ V') := by
  have kill (x : LocalizationAt θ V') : x = 0 := by
    induction x using LocalizedModule.induction_on with
    | _ v s =>
      have eq : LocalizedModule.mk (f v) s = LocalizedModule.mk (0 : V) s :=
        zero.elim _ _
      obtain ⟨a,ha⟩ := LocalizedModule.mk_eq.mp eq
      rw [← LocalizedModule.zero_mk s]
      apply LocalizedModule.mk_eq.mpr
      refine ⟨a,inj ?_⟩
      change f (a.val • s.val • v) = f (a.val • s.val • (0:V'))
      rw [map_smul,map_smul,map_smul,map_smul,map_zero]
      exact ha
  exact ⟨fun x y => (kill x).trans (kill y).symm⟩

variable {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V} {ρ' : GroupAt ℚ_[t] I →* V' ≃ₗ[k] V'}
    {sm : Smooth ρ}

def SpectralComparison.pullback (c : SpectralComparison Z ρ N sm)
    (sm' : Smooth ρ') (f : V' →ₗ[k] V) (inj : Function.Injective f)
    (comm : ∀ g v, f (ρ' g v) = ρ g (f v)) : SpectralComparison Z ρ' N sm' where
  center := c.center
  parameter := c.parameter
  θ := c.θ
  principal := c.principal
  vanishing := by
    let _ : Module Z V := Module.compHom V (c.center.act ρ sm)
    let _ : Module Z V' := Module.compHom V' (c.center.act ρ' sm')
    intro χ lc gen
    apply (c.vanishing χ lc gen).mono
    intro n hn
    let L := levelModule ρ (c.center.central sm (fun _ _ => rfl)) n
    let L' := levelModule ρ' (c.center.central sm' (fun _ _ => rfl)) n
    let F : L' →ₗ[Z] L := {
      toFun := fun v => ⟨f v.val,fun g hg => by rw [← comm,v.property g hg]⟩
      map_add' := fun x y => Subtype.ext (f.map_add _ _)
      map_smul' := fun z x => Subtype.ext (c.center.natural ρ' ρ sm' sm f comm z x.val) }
    exact localized_injection (c.θ χ) F (fun x y h => Subtype.ext (inj (congrArg Subtype.val h))) hn

namespace Cosets
variable {T B : Type} [Group T] [Group B] {Γ : Subgroup B}
    {δ : Γ →* T} {K : Subgroup T} {r r' : B →* GroupAt ℚ_[t] I}

theorem spectral_conjugate (c : SpectralInput δ r K k) (free : Free δ r K)
    (a : G) (eq : ∀ b, r' b * a = a * r b) : Nonempty (SpectralInput δ r' K k) := by
  let _ : MulAction Γ (T ⧸ K) := left δ K
  let M := Ball.tower (r.comp Γ.subtype) (T ⧸ K) k
  let M' := Ball.tower (r'.comp Γ.subtype) (T ⧸ K) k
  have e (γ : Γ) : r'.comp Γ.subtype γ * a = a * r.comp Γ.subtype γ := eq γ.val
  obtain ⟨F,hF,h⟩ := Ball.conjugate e M M'
  exact ⟨{ spectral := fun _ => PrincipalExclusion.restrict (c.spectral free) F hF.1 h }⟩

end Cosets

end
end ACSP.Picard.Sim
