import ACSP.SimFixed

/-!
# Restriction to the identity component

Only the surjectivity and equivariance of restriction are used.
Averaging gives a linear section with the desired transformation law.
The section need not be supported on the identity component.
-/
namespace ACSP.Picard.Sim
open Kernel
noncomputable section

variable {k I V E A : Type} [Field k] [AddCommGroup V] [Module k V]
    [Group E] [TopologicalSpace E] [Group A] {t q : ℕ} [Fact t.Prime]
    {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V} {p : E →* A} {ι : J t I q →* A}

abbrev awayLevel (ι : J t I q →* A) := (M t I q).image (padic_nz t) PadicInt.toZMod ι

structure Restriction (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V) (p : E →* A) (ι : J t I q →* A) where
  r : fixed q ρ →ₗ[k] Kernel.V ((awayLevel ι).comap p) k
  onto : Function.Surjective r
  action : ∀ h g, p g = ι h → ∀ v, ∀ x y : (awayLevel ι).comap p,
    y.val = g⁻¹ * x.val * g → (r v).val y = (r (act q ρ h v)).val x

omit [TopologicalSpace E] in
theorem conjugate_point (h : J t I q) (g : E) (e : p g = ι h)
    (x : (awayLevel ι).comap p) :
    ∃ y : (awayLevel ι).comap p, y.val = g⁻¹ * x.val * g := by
  have mem : p (g⁻¹ * x.val * g) ∈ awayLevel ι := by
    rw [map_mul,map_mul,map_inv,e]
    exact (M t I q).normalizes (padic_nz t) h _ x.property
  exact ⟨⟨_,mem⟩,rfl⟩

theorem Restriction.component [Finite I] (C : Restriction ρ p ι)
    (onto : Function.Surjective p) (tk : (t:k) ≠ 0) :
    Nonempty (ComponentMap (D t I q) ρ p (awayLevel ι) ι (inclusion t I q)) := by
  obtain ⟨L,_,_,π,a,surj,unit,agree⟩ := finite_action q ρ tk
  have respect (l : L) (v w : fixed q ρ) (eq : C.r v = C.r w) :
      C.r (a l v) = C.r (a l w) := by
    obtain ⟨h,rfl⟩ := surj l
    obtain ⟨g,e⟩ := onto (ι h)
    rw [agree]
    apply Subtype.ext
    funext x
    obtain ⟨y,hy⟩ := conjugate_point h g e x
    rw [← C.action h g e v x y hy,← C.action h g e w x y hy,eq]
  obtain ⟨s,sec,eq⟩ := averaged_section unit a C.r C.onto respect
  refine ⟨{
    extend := (fixed q ρ).subtype.comp s
    inj := Subtype.val_injective.comp (Function.LeftInverse.injective (g := C.r) sec)
    level := fun i X f => (s f).property _ (next_block i X)
    action := ?_
  }⟩
  intro h g e f f' he
  have r : C.r (act q ρ h (s f)) = f' := by
    apply Subtype.ext
    funext x
    obtain ⟨y,hy⟩ := conjugate_point h g e x
    rw [← C.action h g e _ _ y hy,sec,he x y hy]
  have u := eq (π h) (s f)
  rw [agree,sec,r] at u
  exact congrArg Subtype.val u

end
end ACSP.Picard.Sim
