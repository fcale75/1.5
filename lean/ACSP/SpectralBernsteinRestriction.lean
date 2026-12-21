import ACSP.PrincipalSocle
import ACSP.BernsteinLocalization
import ACSP.NormalizedComparison

/-! # Restriction of the Bernstein character to the spectral centre

Apply compatibility to any irreducible subrepresentation. The entire
principal series has scalar endomorphisms, so the restriction of its
character is forced. This identifies the spectral denominators and
gives the ordinary Bernstein localization from the spectral one.
-/
namespace ACSP.Picard.Sim
open Principal Ball
noncomputable section
attribute [local instance] LocalComparison.ringZ
variable {I k : Type} [Fintype I] [Field k] {t : ℕ} [Fact t.Prime]
    (P : LocalComparison t I k) (tk : (t:k) ≠ 0)
local notation "F" => ℚ_[t]
local notation "G" => GroupAt ℚ_[t] I

set_option maxHeartbeats 800000 in
theorem LocalComparison.restriction {χ : Torus F I →* kˣ}
    (lc : IsLocallyConstant χ) (m : ℕ) (reg : DistinctOnUnits χ (direction (t := t) F m))
    [Nontrivial (space (upper F I) diag χ)] :
    (principalCharacter tk m reg).comp (toBernstein P.center) =
      P.eval (toralImage (normalized 1 (inverseHalf (Units.mk0 (t:k) tk)) χ)) := by
  obtain ⟨W,st,nw,irr⟩ := Gauss.principal_socle (χ := χ) tk
  let σ : G →* W ≃ₗ[k] W := Shear.restrict (series (upper F I) diag χ) W st
  have sm : Smooth (V := W) (k := k) σ := by
    intro v
    rw [IsLocallyConstant.iff_eventually_eq]
    intro h
    filter_upwards [(Principal.smooth _ _ _ v.val).eventually_eq h] with b hb
    exact Subtype.ext hb
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nw
  let y : W := ⟨x,hx⟩
  have ny : y ≠ 0 := fun h => nx (congrArg Subtype.val h)
  have : Nontrivial W := ⟨y,0,ny⟩
  have e : Embeds (V := W) (upper F I) diag χ σ := ⟨W.subtype,W.subtype_injective,fun _ _ => rfl⟩
  have ad := e.admissible (data t I 0).compact (data t I 0).iw
  obtain ⟨φ,c,ind⟩ := P.attach (X := W) σ sm ad irr
  let q := Units.mk0 (t:k) tk
  have hφ := P.invariant _ _ (ind q rfl (normalized 1 (inverseHalf q) χ)
    (normalized_smooth _ _ lc) (by rw [normalize_cancel]; exact e))
  apply RingHom.ext
  intro z
  have inject (V : Type) [AddCommGroup V] [Module k V] (v : V) (nz : v ≠ 0) :
      Function.Injective (fun c : k => c • v) := smul_left_injective k nz
  apply inject W y ny
  dsimp only
  rw [RingHom.comp_apply,← principal_embedded (X := W) tk m reg sm e,acts_via_bernstein,c,hφ]

theorem LocalComparison.finite_vanishing [Nonempty I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent)
    (van : (LevelSpectrum.ofSpectral (P.spectral tk)).vanishing d) :
    d.bernsteinVanishing tk := by
  let T : TestComparison t I k := {
    Z := P.Z
    center := P.center
    eval := P.eval
    test := by
      intro χ m lc reg nt q hq z nz
      have eq : q = Units.mk0 (t:k) tk := Units.ext hq
      subst q
      rw [← P.restriction tk lc m reg,RingHom.comp_apply] at nz
      obtain ⟨f,hf⟩ := normalized_test (χ := χ)
      refine ⟨f,hf,?_⟩
      rw [← acts_via_bernstein,Ball.principal_scalar tk m reg]
      change principalCharacter tk m reg (toBernstein P.center z) * f.val 1 ≠ 0
      rwa [hf,mul_one] }
  exact d.bernstein_of_test tk T van

end
end ACSP.Picard.Sim
