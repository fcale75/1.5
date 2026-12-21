import ACSP.ComplexSpectralVanishing

/-! # Finite-level spectral vanishing after uniformization

Only ramified toral parameters with regular character and acyclic roots
are requested. The level bound is independent of the parameter. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {I Γ R S D k : Type} [Group Γ] [Group R] [Group S] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {q : ℕ} {a : GroupAt ℚ_[t] I}
    {δ : Γ →* R} {ε : Γ →* S} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
local notation "G" => GroupAt ℚ_[t] I
local notation "P" q => LocalLevel.principal t I q
local notation "J" q:max a:max => LocalLevel.intersection q a
variable [TopologicalSpace R] [TopologicalSpace S] (e : S ≃ₜ* R)
    (diag : ∀ γ, e (ε γ) = δ γ)
local notation "B" => U.comap e.toMulEquiv.toMonoidHom
variable {V W : LocalLevel t I}
attribute [local instance] OrbitSpace.top
variable [IsTopologicalGroup R] [IsTopologicalGroup S] [ContinuousConstSMul Γ D]
    [Fintype I]
open PullSystem.Descent
attribute [local instance] ParabolicCenter.ringZ ComplexLevel.topBase ComplexLevel.topMiddle
variable (C : ParabolicCenter t I k)

include diag in
theorem change_spectral (X : OrbitSpace ε τ (B) D (P q))
    (L : ∀ a, OrbitSpace ε τ (B) D (J q a)) (op : IsOpen (U : Set R))
    (r : weil t →* Torus k I) :
    (OrbitSpace.diagram op (X.changeAway e diag) (fun a => (L a).changeAway e diag)).spectralZero C r ↔
      (OrbitSpace.diagram (op.preimage e.continuous) X L).spectralZero C r := by
  unfold ComplexLevel.spectralZero ComplexLevel.weighted ComplexLevel.operatorAt
  simp only [OrbitSpace.diagram,change_translate e diag]
  rfl

def spectralAtComplex (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I)
    (D : Type) [TopologicalSpace D] [MulAction Γ D] [ContinuousConstSMul Γ D] : Prop :=
  ∃ N : OpenSubgroup (R × G), ∀ U : OpenSubgroup R, IsCompact (U : Set R) →
    ∀ j : ℕ, U.toSubgroup.prod (fullLevel t I j) ≤ N.toSubgroup →
    ∃ (X : OrbitSpace δ τ U.toSubgroup D (P j))
      (L : ∀ g, OrbitSpace δ τ U.toSubgroup D (J j g)),
    ∀ η : Torus ℚ_[t] I →* kˣ, IsLocallyConstant η → RegularCharacter η →
    let r := torusParameter η⁻¹
    IsLocallyConstant r → semisimpleParameter (Sim.diag.comp r) →
    (Set.range (Sim.diag.comp r)).Finite →
    (∃ w : weil t, w.val.2 = 1 ∧ Sim.diag (r w) ≠ 1) →
    (∀ α, DualRoot α → Wild.Acyclic (α.comp r)) →
      (OrbitSpace.diagram U.isOpen X L).spectralZero C r

include diag in
theorem spectralAtComplex.changeAway
    (van : spectralAtComplex C ε τ D) : spectralAtComplex C δ τ D := by
  obtain ⟨N,H⟩ := van
  let φ : R × (G) →* S × (G) :=
    e.symm.toMulEquiv.toMonoidHom.prodMap (MonoidHom.id _)
  have hφ : Continuous φ := e.symm.continuous.prodMap continuous_id
  refine ⟨OpenSubgroup.comap φ hφ N,?_⟩
  intro U cp j le
  let B' := OpenSubgroup.comap e.toMulEquiv.toMonoidHom e.continuous U
  have small : B'.toSubgroup.prod (fullLevel t I j) ≤ N.toSubgroup := by
    rintro ⟨s,g⟩ hs
    have H' : φ (e s,g) ∈ N := le (show (e s,g) ∈ U.toSubgroup.prod (fullLevel t I j) from hs)
    change (e.symm (e s),g) ∈ N at H'
    rwa [e.symm_apply_apply] at H'
  obtain ⟨X,L,h⟩ := H B' (e.toHomeomorph.isCompact_preimage.mpr cp) j small
  refine ⟨OrbitSpace.changeAway e diag X,fun a => OrbitSpace.changeAway e diag (L a),?_⟩
  intro η lc reg r ls semi fin ram ac
  exact (change_spectral e diag C X L U.isOpen r).mpr (h η lc reg ls semi fin ram ac)

set_option maxHeartbeats 2100000 in
theorem spectralAtComplex.levels [T2Space D] [LocallyCompactSpace D] [ContractibleSpace D]
    (tk : (t:k) ≠ 0) (van : spectralAtComplex C δ τ D) :
    ∃ W : OpenSubgroup R, ∀ U : OpenSubgroup R, U ≤ W → IsCompact (U : Set R) →
    let _ : MulAction Γ (R ⧸ U.toSubgroup) := MulAction.compHom _ δ
    ∀ [_hp : ∀ j, ProperlyDiscontinuousSMul Γ (Copies τ (R ⧸ U.toSubgroup) D j)]
      [_hf : ∀ j, IsCancelSMul Γ (Copies τ (R ⧸ U.toSubgroup) D j)],
      Correspondence.vanishing (fun q => PrincipalLevelSpectrum.of_parabolic q C)
        tk τ (R ⧸ U.toSubgroup) D := by
  obtain ⟨N,h⟩ := van
  obtain ⟨B₀,deep⟩ := product_refinement N
  refine ⟨B₀,?_⟩
  intro U le cp
  let _ : MulAction Γ (R ⧸ U.toSubgroup) := MulAction.compHom _ δ
  intro inst hp hf η gen reg fin
  apply Eventually.frequently
  filter_upwards [deep] with j hj
  have small : U.toSubgroup.prod (fullLevel t I j) ≤ N.toSubgroup := by
    intro g hg
    obtain ⟨u,v⟩ := Subgroup.mem_prod.mp hg
    exact hj (Subgroup.mem_prod.mpr ⟨le u,v⟩)
  obtain ⟨X,L,loc⟩ := h U cp j small
  have van := loc η gen.1 gen.2.2.1 reg.smooth reg.semisimple fin reg.ramified reg.generic
  intro n hn eq
  let T := OrbitSpace.diagram U.isOpen X L
  exact (T.localized_iff (fun _ _ => rfl) tk n).mp
    (ComplexLevel.spectralZero.above T C (fun _ _ => rfl) tk van n eq)

end
end ACSP.Picard.Sim.Ball.DoubleCosets
