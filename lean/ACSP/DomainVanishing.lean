import ACSP.DomainQuotients
import ACSP.SpectralConjugation
import ACSP.OneVanishing

/-! # Localized vanishing is invariant under equivariant homeomorphisms

Naturality of the center makes the injection on the direct limits
linear over the center. No choice of its generators is needed.
-/
namespace ACSP.Picard.Sim
open Ball NumberField Shear
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Finite I]
    {A B : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k A} {T : PullSystem t I k B}
attribute [local instance] SplitVanishing.ringZ

def SplitVanishing.restrict (v : SplitVanishing T)
    (f : S.Limit →ₗ[k] T.Limit) (inj : Function.Injective f)
    (comm : ∀ a x, f (S.rep a x) = T.rep a (f x)) : SplitVanishing S where
  Z := v.Z
  center := v.center
  ν := v.ν
  θ := v.θ
  principal := v.principal
  vanishing := by
    let _ : Module v.Z S.Limit := Module.compHom S.Limit (v.center.act S.rep S.smooth)
    let _ : Module v.Z T.Limit := Module.compHom T.Limit (v.center.act T.rep T.smooth)
    let F : S.Limit →ₗ[v.Z] T.Limit := {
      toFun := f
      map_add' := f.map_add
      map_smul' := v.center.natural S.rep T.rep S.smooth T.smooth f comm }
    intro ξ lc gen
    exact localized_injection (v.θ ξ) F inj (v.vanishing ξ lc gen)

variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
open Away
attribute [local instance] hausdorff disconnected_space

theorem Away.Ambient.change_domain {H : Mat E} {M : Ambient t H}
    {τ : I → E →+* ℚ_[t]} {D D' : Domain (GU H)}
    (e : D'.D ≃ₜ D.D) (act : ∀ (g : GU H) x, e (g • x) = g • e x)
    (v : M.vanishing k τ D') : M.vanishing k τ D := by
  obtain ⟨V,h⟩ := v
  refine ⟨V,?_⟩
  intro U hu
  let _ : MulAction (GU H) (M.T ⧸ U.toSubgroup) := Cosets.left M.diag U.toSubgroup
  obtain ⟨f,inj,comm⟩ := changeBase_limit ((atSplit τ (fun _ => 1)).comp (GU H).subtype)
    (M.T ⧸ U.toSubgroup) e act k
  exact ⟨(h U hu).some.restrict f inj comm⟩

end
end ACSP.Picard.Sim
