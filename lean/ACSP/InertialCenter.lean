import ACSP.InertialParameter
import ACSP.FixedToralVanishing
import ACSP.PrincipalSeriesSupport

/-! # Only inertia is needed in the local comparison for the surface

Use an inertial parameter in a basis matching the inducing character.
A central operator killing an irreducible must belong to its support
ideal. There is no choice of normalization on Frobenius in this input. -/
namespace ACSP.Picard.Sim
open LocalInertia ClassSet Weil
noncomputable section

structure InertialCenter (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
  Z : Type
  [ringZ : CommRing Z]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  eval : (weil t →* GroupAt k I) → Z →+* k
  attach : ∀ {X : Type} [AddCommGroup X] [Module k X] [Nontrivial X]
    (σ : GroupAt ℚ_[t] I →* X ≃ₗ[k] X) (sm : Smooth σ), Admissible σ →
    (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
    ∀ (q : kˣ), q.val = (t : k) → ∀ η : Torus ℚ_[t] I →* kˣ, IsLocallyConstant η →
      (∀ i, ∃ w ∈ weilWild t, Function.Injective ((torusParameter η w).2 i)) →
      Principal.Embeds (upper ℚ_[t] I) diag (halfModulus t I q * η) σ →
      ∃ φ : weil t →* GroupAt k I, (∀ w : weil t, w.val.2 = 1 → φ w = toralImage η w) ∧
        letI : Module Z X := Module.compHom X (center.act σ sm)
        Nontrivial (LocalizationAt (eval φ) X)

attribute [local instance] InertialCenter.ringZ
variable {I k : Type} [Fintype I] [Field k] {t : ℕ} [Fact t.Prime]

theorem normalized_inertia (μ : kˣ) (ν : I → Fin 3 → kˣ) (χ : Torus ℚ_[t] I →* kˣ)
    (w : weil t) (hw : w.val.2 = 1) :
    toralImage (normalized μ ν χ) w = toralImage χ w := by
  apply congrArg diag
  refine Prod.ext ?_ (funext fun i => funext fun j => ?_)
  · rw [normalized_multiplier]
    change μ ^ w.val.2.toAdd * _ = χ (multiplierUnit (artin t w))
    rw [hw]
    simp
  change constituent (torusParameter (normalized μ ν χ)) i j w = _
  rw [normalized_parameter]
  change ν i j ^ w.val.2.toAdd * χ (diagonalUnit i j (artin t w)) = _
  rw [hw]
  simp
  rfl

theorem annihilator_support {Z X : Type} [CommRing Z] [AddCommGroup X] [Module Z X]
    (θ : Z →+* k) (h : Nontrivial (LocalizationAt θ X)) (z : Z)
    (kill : ∀ x : X, z • x = 0) : z ∈ RingHom.ker θ := by
  by_contra nz
  let u : denominators θ := ⟨z,fun e => nz (RingHom.mem_ker.mpr e)⟩
  have zero (x : X) : u • x = 0 := kill x
  have vanish (v : LocalizationAt θ X) : v = 0 := by
    induction v using LocalizedModule.induction_on with
    | _ x s =>
      rw [← LocalizedModule.zero_mk s]
      exact LocalizedModule.mk_eq.mpr ⟨u,by rw [smul_zero,smul_zero,smul_comm u s,zero,smul_zero]⟩
  obtain ⟨a,b,ne⟩ := h.exists_pair_ne
  exact ne ((vanish a).trans (vanish b).symm)

def InertialCenter.toral [IsAlgClosed k] (P : InertialCenter t I k) (nt : (t:k) ≠ 0) :
    ToralCenter t I k where
  Z := P.Z
  center := P.center
  eval := P.eval
  compare := by
    intro X _ _ σ sm irr y A m dist χ scalar
    have ad := (Principal.embeds sm A).admissible (data t I m).compact (data t I m).iw
    have : Nontrivial X := by
      obtain ⟨g,_,ne⟩ := A.witness
      exact ⟨y,0,fun h => ne (congrFun ((congrArg A.f h).trans (map_zero _)) g)⟩
    let q := Units.mk0 (t:k) nt
    have sep (i : I) : ∃ w ∈ weilWild t,
        Function.Injective ((torusParameter (normalized 1 (inverseHalf q) A.χ) w).2 i) := by
      obtain ⟨w,hw,h⟩ := separates_inertia A.χ A.lc m dist i
      have r : torusParameter (normalized 1 (inverseHalf q) A.χ) w = torusParameter A.χ w :=
        diagonal_injective (normalized_inertia _ _ _ w hw.2)
      exact ⟨w,hw,by rw [r]; exact h⟩
    obtain ⟨φ,hφ,live⟩ := P.attach σ sm ad irr q rfl _ (normalized_smooth _ _ A.lc) sep
      (normalize_embedding sm A q)
    obtain ⟨μ,ν,rfl⟩ := parameter_of_inertia A.χ A.lc m dist φ (fun w hw =>
      (hφ w hw).trans (normalized_inertia _ _ _ w hw))
    let _ : Module P.Z X := Module.compHom X (P.center.act σ sm)
    refine ⟨μ,ν,fun z hz => annihilator_support _ (X := X) live z ?_⟩
    intro x
    change P.center.act σ sm z x = 0
    rw [scalar,RingHom.mem_ker.mp hz,zero_smul]

end
end ACSP.Picard.Sim
