import ACSP.NearbyEigen
import ACSP.ComponentComparison

/-!
# Lifting one eigencharacter at a fixed level away from t

The first lemma treats a restriction map defined on the full space.
For a single component the proof below evaluates the translates of
one lift at nearby rational points. Only the original continuous
character needs to be defined on the completion.
-/
namespace ACSP.Picard.Sim
open Kernel Levels Frequency
noncomputable section
variable {k I V E A : Type} [Field k] [AddCommGroup V] [Module k V]
    [Group E] [TopologicalSpace E] [Group A] {t q : ℕ} [Fact t.Prime]
    {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V} {p : E →* A} {ι : J t I q →* A}

theorem lift_character [Finite I] (onto : Function.Surjective p) (tk : (t:k) ≠ 0)
    (r : fixed q ρ →ₗ[k] Kernel.V ((awayLevel ι).comap p) k)
    (action : ∀ h g, p g = ι h → ∀ v, ∀ x y : (awayLevel ι).comap p,
      y.val = g⁻¹ * x.val * g → (r v).val y = (r (act q ρ h v)).val x)
    {χ : J t I q →* kˣ} {f : Kernel.V ((awayLevel ι).comap p) k}
    (mem : f ∈ LinearMap.range r) (eig : CharacterAt p (awayLevel ι) ι χ f) :
    ∃ v : fixed q ρ, r v = f ∧ Eigen (ρ.comp (inclusion t I q)) χ v.val := by
  obtain ⟨L,_,_,π,a,surj,unit,agree⟩ := finite_action q ρ tk
  have respect (l : L) (v w : fixed q ρ) (eq : r.rangeRestrict v = r.rangeRestrict w) :
      r.rangeRestrict (a l v) = r.rangeRestrict (a l w) := by
    obtain ⟨h,rfl⟩ := surj l
    obtain ⟨g,e⟩ := onto (ι h)
    rw [agree]
    have vw : r v = r w := congrArg Subtype.val eq
    refine Subtype.ext (show r _ = r _ from Subtype.ext ?_)
    funext x
    obtain ⟨y,hy⟩ := conjugate_point h g e x
    rw [← action h g e _ x y hy,← action h g e _ x y hy,vw]
  have sur : Function.Surjective r.rangeRestrict := by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  obtain ⟨s,sec,eq⟩ := averaged_section (Y := ↥(LinearMap.range r)) unit a r.rangeRestrict sur respect
  let z : LinearMap.range r := ⟨f,mem⟩
  have sz : r (s z) = f := congrArg Subtype.val (sec z)
  refine ⟨s z,sz,?_⟩
  intro h
  obtain ⟨g,e⟩ := onto (ι h)
  have he : r.rangeRestrict (act q ρ h (s z)) = (χ h : k) • z := by
    refine Subtype.ext (show r _ = (χ h : k) • f from Subtype.ext ?_)
    funext x
    obtain ⟨y,hy⟩ := conjugate_point h g e x
    rw [← action h g e _ x y hy,sz]
    exact eig h g e x y hy
  have u := eq (π h) (s z)
  rw [agree,sec,he,map_smul] at u
  exact congrArg Subtype.val u

open Arithmetic
variable {Γ : Type} [Group Γ] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] {d : Γ →* A} {U W : OpenSubgroup A}

/-- The restriction of the cohomology of the variety to one component.
The action formula is an equality of homomorphisms on the discrete group. -/
structure Component (d : Γ →* A) (W : OpenSubgroup A) (ι : J t I q →* A)
    (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V) where
  read : fixed q ρ →ₗ[k] degreeOne d W k
  onto : Function.Surjective read
  rational : ∀ h (v : fixed q ρ) (γ : Γ), (ι h)⁻¹ * d γ ∈ W →
    ∀ x y : lattice d W, y.val = γ⁻¹ * x.val * γ →
      evaluateClass d W k (read v) (.ofMul y) =
        evaluateClass d W k (read (act q ρ h v)) (.ofMul x)

set_option maxHeartbeats 800000 in
theorem Component.lift [Finite I] (S : Component d W ι ρ)
    (cp : IsCompact (U : Set A)) (dense : DenseRange d)
    (tk : (t:k) ≠ 0)
    (le : awayLevel ι ≤ W.toSubgroup)
    {χ : J t I q →* kˣ} {f : Kernel.V ((awayLevel ι).comap (Arithmetic.p d U)) k}
    (F : Kernel.V (pre (Arithmetic.p d U) W) k)
    (hf : Levels.restrict (Subgroup.comap_mono le) F = f) (ne : f ≠ 0)
    (eig : CharacterAt (Arithmetic.p d U) (awayLevel ι) ι χ f) :
    ∃ v : fixed q ρ, v.val ≠ 0 ∧ Eigen (ρ.comp (inclusion t I q)) χ v.val := by
  let r := (evaluateClass d W k).toLinearMap.comp S.read
  obtain ⟨v,hv⟩ := S.onto (onComponent (j d U) (Arithmetic.p d U) W F)
  refine nearby_eigen (j := j d U) (U := W) (projection_continuous _ _)
    (properties d U cp dense).1 (rational_dense d (cosetAction d U)) tk le r
    S.rational F hf ne eig v ?_
  change evaluateClass d W k (S.read v) = _
  rw [hv,evaluate_onComponent]

end
end ACSP.Picard.Sim
