import ACSP.FullTowerFixed

/-! # The tower vanishes at a parameter exactly when cofinally many levels do

The principal levels used in the converse may depend on the parameter.
-/
namespace ACSP.Picard.Sim.Ball.LocalTower
open Filter Topology LocalLevel
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    (D : LocalTower t I k A) (P : SpectralData t I k)
attribute [local instance] SpectralData.ringZ
local notation "K" => LocalLevel.principal t I
local notation "G" => GroupAt ℚ_[t] I

local notation "towerZ" => Module.compHom D.Limit (P.center.act D.rep D.smooth)

theorem localized_cover (θ : P.Z →+* k) :
    letI : Module P.Z D.Limit := towerZ
    ∀ x : LocalizationAt θ D.Limit, ∀ᶠ n in atTop,
      x ∈ localizedFixed (denominators θ) (D.principalAction P n) := by
  let _ : Module P.Z D.Limit := towerZ
  intro x
  let S := denominators θ
  let i := LocalizedModule.mkLinearMap S D.Limit
  obtain ⟨⟨y,s⟩,rfl⟩ := IsLocalizedModule.mk'_surjective S i x
  obtain ⟨U,b,rfl⟩ := Module.DirectLimit.exists_of y
  filter_upwards [U.cofinal] with n hn
  intro g
  have hg : g.val ∈ U.group := (show (K n).group ≤ U.group from hn) g.property
  have allowed : U.allows U g.val := fun _ hu =>
    U.group.mul_mem (U.group.mul_mem (U.group.inv_mem hg) hu) hg
  have fixed : D.principalAction P n g (D.inc U b) = D.inc U b :=
    (D.translation allowed b).trans (congrArg (D.inc U) (D.fix allowed hg b))
  change fractionMap S (D.principalAction P n g) (IsLocalizedModule.mk' i (D.inc U b) s) =
    IsLocalizedModule.mk' i (D.inc U b) s
  rw [fractionMap,IsLocalizedModule.map_mk',fixed]

theorem vanishes_iff_finite (d : D.restriction.Descent) :
    D.vanishes P ↔ d.finiteVanishing P := by
  let _ : Module P.Z D.Limit := towerZ
  constructor
  · intro h η gen ram
    apply Filter.Eventually.frequently
    filter_upwards with n
    let θ := P.eval (toralImage η)
    let _ : Module P.Z (A (K n)) := Module.compHom (A (K n)) (d.levelAct P n)
    have zero : Subsingleton (LocalizationAt θ D.Limit) := h η gen ram
    exact ⟨fun x y => (D.localizedInvariants P d n θ).injective
      (Subtype.ext (zero.elim _ _))⟩
  intro h η gen ram
  let θ := P.eval (toralImage η)
  refine ⟨?_⟩
  intro x y
  obtain ⟨n,hn,hx,hy⟩ := ((h η gen ram).and_eventually
    ((D.localized_cover P θ x).and (D.localized_cover P θ y))).exists
  let _ : Module P.Z (A (K n)) := Module.compHom (A (K n)) (d.levelAct P n)
  let e := D.localizedInvariants P d n θ
  have zero : Subsingleton (LocalizationAt θ (A (K n))) := hn
  exact congrArg Subtype.val (e.symm.injective
    (zero.elim (e.symm ⟨x,hx⟩) (e.symm ⟨y,hy⟩)))

end
end ACSP.Picard.Sim.Ball.LocalTower
