import ACSP.AnalyticAdelicTower
import ACSP.TowerScalarComparison

/-! # From spectral localization on the full tower to the finite Hecke centre

The map at a principal level is a composite of three injections. Descent
gives the first, comparison on principal levels gives the second, and
cofinality gives the last. Naturality suffices for the spectral action. -/
namespace ACSP.Picard.Sim.Ball
open Filter CosetInduction PullSystem.Descent LocalInertia Weil Generation ClassSet
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {B : LocalLevel t I → Type} [∀ U, AddCommGroup (B U)] [∀ U, Module k (B U)]
    {S : PullSystem t I k A} {T : LocalTower t I k B}
    (f : FiniteComparison S T.restriction) (d : S.Descent)
    (C : ParabolicCenter t I k)
attribute [local instance] ParabolicCenter.ringZ

def LocalTower.zeroAt (T : LocalTower t I k B) (C : ParabolicCenter t I k)
    (r : weil t →* Torus k I) : Prop :=
  letI := Module.compHom T.Limit (C.center.act T.rep T.smooth)
  Subsingleton (LocalizationAt (C.eval (Sim.diag.comp r)) T.Limit)

theorem FiniteComparison.restrictZero (r : weil t →* Torus k I)
    (v : T.zeroAt C r) (f : FiniteComparison S T.restriction) :
    letI := Module.compHom S.Limit (C.center.act S.rep S.smooth)
    Subsingleton (LocalizationAt (C.eval (Sim.diag.comp r)) S.Limit) := by
  let _ := Module.compHom S.Limit (C.center.act S.rep S.smooth)
  let _ := Module.compHom T.Limit (C.center.act T.rep T.smooth)
  let l := T.toFull.comp f.limitMap
  have intertwine (a : GroupAt ℚ_[t] I) (x : S.Limit) : l (S.rep a x) = T.rep a (l x) := by
    rw [LinearMap.comp_apply,f.limitMap_action,T.intertwine]
    rfl
  let u : S.Limit →ₗ[C.Z] T.Limit := {
    toFun := l
    map_add' := map_add _
    map_smul' := C.center.natural _ _ S.smooth T.smooth l intertwine }
  exact localized_injection _ u (T.injective.comp f.limit_injective) v

variable (q : ℕ)
local notation "R" => Subring.center (HeckeFunction (fullLevel t I q) k)

theorem PullSystem.Descent.central_inc (z : C.Z) (x : A q) :
    S.inc q (d.convolutionAction q (convolutionCenterMap q C.center z).val x) =
      C.center.act S.rep S.smooth z (S.inc q x) := by
  change S.inc q (d.operate q (convolutionCenterMap q C.center z).val.operator x) = _
  rw [d.apply_operate]
  unfold origin
  rw [HeckeFunction.operator_origin,center_weights]
  exact (fixed_action (fullLevel t I q) (full_open q) C.center S.rep S.smooth z
    (v := S.inc q x) (fun _ hg => S.fixed hg x)).symm

include f in
theorem FiniteComparison.convolution_zero (r : weil t →* Torus k I)
    (v : T.zeroAt C r) (n : Ideal (R)) [n.IsMaximal]
    (eq : n.comap (convolutionCenterMap q C.center) = RingHom.ker (C.eval (Sim.diag.comp r))) :
    d.convolutionZero q n := by
  let _ := Module.compHom S.Limit (C.center.act S.rep S.smooth)
  let ρ := (d.convolutionAction q).comp (Subring.center _).subtype
  let _ := Module.compHom (A q) ρ
  apply (localization_zero_iff n.primeCompl (A q)).mpr
  intro x
  obtain ⟨z,hz⟩ := (localization_zero_iff (denominators (C.eval (Sim.diag.comp r))) S.Limit).mp
    (f.restrictZero C r v) (S.inc q x)
  have nz : convolutionCenterMap q C.center z.val ∉ n := by
    intro m
    exact z.property (RingHom.mem_ker.mp (eq ▸
      (show z.val ∈ n.comap (convolutionCenterMap q C.center) from m)))
  refine ⟨⟨_,nz⟩,d.inj q ?_⟩
  change S.inc q (d.convolutionAction q (convolutionCenterMap q C.center z.val).val x) = _
  rw [d.central_inc C,map_zero]
  exact hz

end
end ACSP.Picard.Sim.Ball
