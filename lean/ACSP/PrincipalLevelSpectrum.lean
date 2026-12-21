import ACSP.PrincipalFixedCenter

/-! # Spectral specialization on an irreducible principal series constituent

The only local comparison needed here is the action of the spectral
centre on the fixed vectors of an irreducible constituent. We use
geometric reciprocity. The inducing character in the hypothesis
is normalized. -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction ClassSet Weil Generation
noncomputable section
variable {I k V : Type} [Field k] [AddCommGroup V] [Module k V] {t : ℕ} [Fact t.Prime]
    [Fintype I] (q : ℕ) (σ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)
local notation "G" => GroupAt ℚ_[t] I
local notation "J" => fullLevel t I q
local notation "M" => ((G) ⧸ J) →₀ k
local notation "H" => hecke (J) k
local notation "Zq" => Subring.center (H)
local notation "δ" => origin t I k q
local notation "L" => fixedSpace σ (J)

open LocalInertia PullSystem.Descent
local notation "Cq" => Subring.center (HeckeFunction (fullLevel t I q) k)

def fixedIdeal {y : V} (fix : ∀ g ∈ J, σ g y = y) : Ideal (Cq) :=
  (vectorIdeal q σ fix).comap HeckeFunction.centerEquiv

omit [Fintype I] in
theorem fixedIdeal_mem {y : V} (fix : ∀ g ∈ J, σ g y = y) (u : Cq) :
    u ∈ fixedIdeal q σ fix ↔ evaluate σ fix u.val.weights = 0 := by
  rw [fixedIdeal,Ideal.mem_comap,mem_vectorIdeal,HeckeFunction.center_operator,
    origin,HeckeFunction.operator_origin]

theorem fixedIdeal_maximal [IsAlgClosed k] (tk : (t:k) ≠ 0)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) (ad : Admissible σ)
    (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
    {y : V} (fix : ∀ g ∈ J, σ g y = y) (ny : y ≠ 0) :
    (fixedIdeal q σ fix).IsMaximal := by
  have := vectorIdeal_maximal q σ tk irr ad F fix ny
  exact Ideal.comap_isMaximal_of_surjective _ HeckeFunction.centerEquiv.surjective

structure PrincipalLevelSpectrum (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k]
    (q : ℕ) where
  Z : Type
  [ringZ : CommRing Z]
  specialize : Z →+* Subring.center (HeckeFunction (fullLevel t I q) k)
  eval : (weil t →* Torus k I) → Z →+* k
  principal : ∀ {V : Type} [AddCommGroup V] [Module k V] [Nontrivial V]
    (σ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V), Smooth σ → Admissible σ →
    (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
    ∀ b : kˣ, b.val = (t:k) → ∀ η : Torus ℚ_[t] I →* kˣ, IsLocallyConstant η →
    Principal.Embeds (upper ℚ_[t] I) diag (halfModulus t I b * η) σ →
    ∀ y (fix : ∀ g ∈ fullLevel t I q, σ g y = y) (z : Z),
      evaluate σ fix (specialize z).val.weights = eval (torusParameter η⁻¹) z • y

attribute [local instance] PrincipalLevelSpectrum.ringZ ParabolicCenter.ringZ

def PrincipalLevelSpectrum.of_parabolic (P : ParabolicCenter t I k) : PrincipalLevelSpectrum t I k q where
  Z := P.Z
  specialize := convolutionCenterMap q P.center
  eval r := P.eval (diag.comp r)
  principal := by
    intro W _ _ _ ρ sm _ _ b hb η lc emb y fix z
    rw [center_weights,← fixed_action _ _ P.center ρ sm z fix,
      P.embedded ρ sm b hb η lc emb,ParabolicCenter.arithmetic,dual_toral]
    rfl

set_option maxHeartbeats 1800000 in
theorem PrincipalLevelSpectrum.contraction [IsAlgClosed k] [Nonempty I]
    (P : PrincipalLevelSpectrum t I k q) (F : Type) [Field F] [Finite F]
    [Algebra F k] [Algebra.IsAlgebraic F k] (tk : (t:k) ≠ 0) (sm : Smooth σ)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) {y : V}
    (A : Induced σ (upper ℚ_[t] I) diag (K t I) y) (fix : ∀ g ∈ J, σ g y = y) :
    let η := normalized 1 (inverseHalf (Units.mk0 (t:k) tk)) A.χ
    (fixedIdeal q σ fix).IsMaximal ∧
      (fixedIdeal q σ fix).comap P.specialize = RingHom.ker (P.eval (torusParameter η⁻¹)) := by
  intro η
  obtain ⟨g,_,ne⟩ := A.witness
  have ny : y ≠ 0 := fun h => ne (congrFun ((congrArg A.f h).trans (map_zero _)) g)
  have : Nontrivial V := ⟨⟨y,0,ny⟩⟩
  have ad := (Principal.embeds sm A).admissible (data t I 0).compact (data t I 0).iw
  refine ⟨fixedIdeal_maximal q σ tk irr ad F fix ny,?_⟩
  ext z
  rw [Ideal.mem_comap, fixedIdeal_mem, RingHom.mem_ker,
    P.principal σ sm ad irr (Units.mk0 (t:k) tk) rfl η (normalized_smooth _ _ A.lc)
      (normalize_embedding sm A _) y fix z,smul_eq_zero,or_iff_left ny]

end
end ACSP.Picard.Sim.Ball
