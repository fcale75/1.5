import ACSP.DetectEigen
import ACSP.TranslateNear
import ACSP.SimRestriction

/-!
# Lifting the character detected at one point of the completion

Choose x where the given continuous character is nonzero. Lift its
restriction to the rational lattice to a class v on the tower. For
each h, evaluating hv on rational points close to x gives the value
at the conjugate of x. Hence the character projection of v is
nonzero. No other discrete character has to extend continuously.
-/
namespace ACSP.Picard.Sim
open Levels Kernel Frequency Filter Topology
noncomputable section
variable {k I V E A Γ : Type} [Field k] [AddCommGroup V] [Module k V]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group Γ]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] {t q : ℕ} [Fact t.Prime]
    {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V} {p : E →* A} {ι : J t I q →* A}
    {j : Γ →* E} {U : OpenSubgroup A}

set_option maxHeartbeats 800000 in
theorem nearby_eigen [Finite I] (ct : Continuous p) (onto : Function.Surjective p)
    (dense : DenseRange j) (tk : (t:k) ≠ 0) (le : awayLevel ι ≤ U.toSubgroup)
    (r : fixed q ρ →ₗ[k] (Additive ((pre p U).comap j) →+ k))
    (action : ∀ h (v : fixed q ρ) (γ : Γ), (ι h)⁻¹ * p (j γ) ∈ U →
      ∀ x y : (pre p U).comap j, y.val = γ⁻¹ * x.val * γ →
        r v (.ofMul y) = r (act q ρ h v) (.ofMul x))
    {χ : J t I q →* kˣ} {f : Kernel.V ((awayLevel ι).comap p) k}
    (F : Kernel.V (pre p U) k) (hf : Levels.restrict (Subgroup.comap_mono le) F = f)
    (ne : f ≠ 0) (eig : CharacterAt p (awayLevel ι) ι χ f)
    (v : fixed q ρ) (hv : r v = discrete j (pre p U) k F) :
    ∃ w : fixed q ρ, w.val ≠ 0 ∧ Eigen (ρ.comp (inclusion t I q)) χ w.val := by
  obtain ⟨x,nz⟩ : ∃ x, f.val x ≠ 0 := by
    by_contra! h
    exact ne (Subtype.ext (funext h))
  let sub : (awayLevel ι).comap p ≤ pre p U := Subgroup.comap_mono le
  let X := Subgroup.inclusion sub x
  let l := comap (atLevel j (pre p U)) (𝓝 X)
  have : l.NeBot := near_nonempty ct dense X
  let test : (pre p U).comap j → fixed q ρ →ₗ[k] k := fun z => {
    toFun := fun w => r w (.ofMul z)
    map_add' := fun w u => by rw [map_add]; rfl
    map_smul' := fun a w => by rw [map_smul]; rfl }
  have ev (h : J t I q) : ∀ᶠ z in l, test z (act q ρ h v) = (χ h : k) * f.val x := by
    obtain ⟨g,hg⟩ := onto (ι h)
    obtain ⟨y,hy⟩ := conjugate_point h g hg x
    let Y := Subgroup.inclusion sub y
    have val : F.val Y = (χ h : k) * f.val x :=
      (congrArg (fun w : Kernel.V ((awayLevel ι).comap p) k => w.val y) hf).trans
        (eig h g hg x y hy)
    filter_upwards [translate_near ct dense F g hg X Y hy] with z hz
    obtain ⟨γ,hγ,u,hu,eq⟩ := hz
    change r _ _ = _
    rw [← action h v γ hγ z u hu,hv]
    exact eq.trans val
  obtain ⟨L,_,_,π,a,surj,unit,agree⟩ := finite_action q ρ tk
  obtain ⟨w,nw,ew⟩ := detect_eigen (act q ρ) χ π surj unit
    (fun h g e => by rw [← agree,← agree,e]) l test v _ nz ev
  exact ⟨w,fun h => nw (Subtype.ext h),fun g => congrArg Subtype.val (ew g)⟩

end
end ACSP.Picard.Sim
