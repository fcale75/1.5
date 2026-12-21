import ACSP.WildTraceRegular

/-! # A point of spectral support from a comparison of wild traces

Only the ideal of evaluation must be independent of the basis. No
character on the scalar factor of the dual group is prescribed. -/
namespace ACSP.Picard.Sim
open LocalInertia ClassSet Weil Generation
open scoped Matrix
noncomputable section

structure WildTraceCenter (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
  Z : Type
  [ringZ : CommRing Z]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  eval : (weil t →* GroupAt k I) → Z →+* k
  invariant : ∀ (φ : weil t →* GroupAt k I) (B : I → Matrix.GeneralLinearGroup (Fin 3) k),
    RingHom.ker (eval (changeBasis B φ)) = RingHom.ker (eval φ)
  attach : ∀ {X : Type} [AddCommGroup X] [Module k X] [Nontrivial X]
    (σ : GroupAt ℚ_[t] I →* X ≃ₗ[k] X) (sm : Smooth σ), Admissible σ →
    (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
    ∀ (q : kˣ), q.val = (t : k) → ∀ η : Torus ℚ_[t] I →* kˣ, IsLocallyConstant η →
      (∀ i, ∃ w ∈ weilWild t, Function.Injective ((torusParameter η w).2 i)) →
      Principal.Embeds (upper ℚ_[t] I) diag (halfModulus t I q * η) σ →
      ∃ φ : weil t →* GroupAt k I, IsLocallyConstant φ ∧
        WildTraces φ (torusParameter η) ∧
        letI : Module Z X := Module.compHom X (center.act σ sm)
        Nontrivial (LocalizationAt (eval φ) X)

attribute [local instance] WildTraceCenter.ringZ
variable {I k : Type} [Fintype I] [Field k] {t : ℕ} [Fact t.Prime]


variable [Nonempty I] [IsAlgClosed k] (P : WildTraceCenter t I k)
local notation "G" => GroupAt ℚ_[t] I

theorem WildTraceCenter.support (tk : (t:k) ≠ 0) {X : Type} [AddCommGroup X] [Module k X]
    {σ : G →* X ≃ₗ[k] X} (sm : Smooth σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    {y : X} (A : Induced σ (upper ℚ_[t] I) diag (K t I) y) (m : ℕ)
    (dist : DistinctOnUnits A.χ (direction (t := t) ℚ_[t] m)) :
    ∃ r : weil t →* Torus k I, WeilRegular r ∧
      ∀ z, P.eval (diag.comp r) z ≠ 0 → ∃ c : k, c ≠ 0 ∧ ∀ v, P.center.act σ sm z v = c • v := by
  obtain ⟨χ,scalar⟩ := A.central_character (data t I m).compact (data t I m).iw sm irr P.center
  have ad := (Principal.embeds sm A).admissible (data t I m).compact (data t I m).iw
  have : Nontrivial X := by
    obtain ⟨g,_,ne⟩ := A.witness
    exact ⟨y,0,fun h => ne (congrFun ((congrArg A.f h).trans (map_zero _)) g)⟩
  let q := Units.mk0 (t:k) tk
  have sep (i : I) : ∃ w ∈ weilWild t,
      Function.Injective ((torusParameter (normalized 1 (inverseHalf q) A.χ) w).2 i) := by
    obtain ⟨w,hw,h⟩ := separates_inertia A.χ A.lc m dist i
    have r : torusParameter (normalized 1 (inverseHalf q) A.χ) w = torusParameter A.χ w :=
      diagonal_injective (normalized_inertia _ _ _ w hw.2)
    exact ⟨w,hw,by rw [r]; exact h⟩
  obtain ⟨φ,lc,tr,live⟩ := P.attach σ sm ad irr q rfl _ (normalized_smooth _ _ A.lc) sep
    (normalize_embedding sm A q)
  obtain ⟨B,r,eq,reg⟩ := regular_of_traces tk φ _ lc
    (torusParameter_smooth (normalized_smooth _ _ A.lc)) tr sep
  let _ : Module P.Z X := Module.compHom X (P.center.act σ sm)
  refine ⟨r,reg,fun z nz => ⟨χ z,fun hz => ?_,scalar z⟩⟩
  apply nz
  apply RingHom.mem_ker.mp
  rw [eq,P.invariant]
  apply annihilator_support _ (X := X) live z
  intro x
  change P.center.act σ sm z x = 0
  rw [scalar,hz,zero_smul]

end
end ACSP.Picard.Sim
