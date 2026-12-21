import ACSP.ConvolutionLocalization

/-! # Geometric parameters and the convolution centre

Contraction to the spectral centre commutes with the change of
Hecke algebra. The equivalence holds separately at every level. -/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open CosetInduction Filter LocalInertia Weil Generation
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] WildTraceCenter.ringZ ParabolicCenter.ringZ
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent) (P : ParabolicCenter t I k)
local notation "G" => GroupAt ℚ_[t] I
local notation "H" q => hecke (fullLevel t I q) k
local notation "R" q => Subring.center (H q)


local notation "D" q => Subring.center (HeckeFunction (fullLevel t I q) k)
local notation "E" q => (HeckeFunction.centerEquiv : (D q) ≃+* (R q))

theorem contract_center (q : ℕ) (m : Ideal (D q)) (n : Ideal (R q))
    (same : m = n.comap (E q)) :
    m.comap (convolutionCenterMap q P.center) = n.comap (heckeCenterMap q P.center) := by
  ext z
  rw [same]
  change (E q) ((E q).symm (heckeCenterMap q P.center z)) ∈ n ↔ _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem above_center_iff (q : ℕ) (J : Ideal P.Z) :
    (∀ m : Ideal (D q), ∀ [_hm : m.IsMaximal],
      m.comap (convolutionCenterMap q P.center) = J → d.convolutionZero q m) ↔
    (∀ n : Ideal (R q), ∀ [_hn : n.IsMaximal],
      n.comap (heckeCenterMap q P.center) = J → d.vanishesAtIdeal q n) := by
  constructor
  · intro h n hn e
    let m := n.comap (E q)
    have hm : m.IsMaximal := Ideal.comap_isMaximal_of_surjective _ (E q).surjective
    exact (d.convolution_iff q m n rfl).mp (h m ((contract_center P q m n rfl).trans e))
  intro h m hm e
  let n := m.comap (E q).symm
  have hn : n.IsMaximal := Ideal.comap_isMaximal_of_surjective _ (E q).symm.surjective
  have same : m = n.comap (E q) := by
    ext u
    change u ∈ m ↔ (E q).symm ((E q) u) ∈ m
    rw [RingEquiv.symm_apply_apply]
  exact (d.convolution_iff q m n same).mpr (h n ((contract_center P q m n same).symm.trans e))

def convolutionVanishing : Prop :=
  ∀ r : weil t →* Torus k I, WeilRegular r → (Set.range (diag.comp r)).Finite →
    (RingHom.ker (P.eval (diag.comp r))).IsMaximal →
    ∃ᶠ q in atTop, ∀ n : Ideal (D q), ∀ [_hn : n.IsMaximal],
      n.comap (convolutionCenterMap q P.center) = RingHom.ker (P.eval (diag.comp r)) →
        d.convolutionZero q n

theorem convolutionVanishing_iff :
    d.convolutionVanishing P ↔ d.geometricVanishing P := by
  unfold convolutionVanishing geometricVanishing
  simp only [above_center_iff]

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
