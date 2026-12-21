import ACSP.GoodDegree
import ACSP.SmoothAdelic
import ACSP.UpperUnits

/-! # A Borel functional detects spherical vectors through translations away from the prime -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil
noncomputable section
variable {P k A X : Type} [Field P] [Field k] [Group A] [AddCommGroup X] [Module k X]
    {U : Subgroup A} {O : Subring P} {σ : A →* X ≃ₗ[k] X} {i : GL (Fin 2) P →* A}

/-- The inducing characters here use unnormalized induction. -/
structure BorelTest (i : GL (Fin 2) P →* A) (σ : A →* X ≃ₗ[k] X) where
  f : X →ₗ[k] k
  nz : f ≠ 0
  α : Pˣ →* kˣ
  β : Pˣ →* kˣ
  upper : ∀ (g : GL (Fin 2) P) (a b : Pˣ), g.val 1 0 = 0 →
    g.val 0 0 = a.val → g.val 1 1 = b.val →
    ∀ x, f (σ (i g) x) = (α a).val * (β b).val * f x

theorem detects {f : X →ₗ[k] k} (ne : f ≠ 0)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) {x : X}
    (e : ∀ g, f (σ g x) = 0) : x = 0 := by
  let W : Submodule k X := ⨅ g, (f.comp (σ g).toLinearMap).ker
  have mem (y : X) : y ∈ W ↔ ∀ g, f (σ g y) = 0 := Submodule.mem_iInf (fun g => (f.comp (σ g).toLinearMap).ker)
  have st : Stable σ W := by
    intro g y h
    apply (mem _).mpr
    intro a
    rw [← LinearEquiv.mul_apply,← map_mul]
    exact (mem y).mp h _
  by_contra nx
  have h : W ≠ ⊥ := by
    intro z
    have hx := (mem x).mpr e
    rw [z,Submodule.mem_bot] at hx
    exact nx hx
  apply ne
  ext y
  have eq := (mem y).mp (by rw [irr W st h]; exact Submodule.mem_top) 1
  simpa using eq

theorem upper_decomposition (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (g : GL (Fin 2) P) :
    ∃ b c : GL (Fin 2) P, g = b*c ∧ integralGL O c ∧ b.val 1 0 = 0 ∧
      b.val 0 0 ≠ 0 ∧ b.val 1 1 ≠ 0 := by
  obtain ⟨C,h,_,_⟩ := Picard.clear_entry val g 1 0 1 (by decide)
  let u := GeneralLinearGroup.map O.subtype C
  let b := g*u
  have z : b.val 1 0 = 0 := h
  have d := ((isUnit_iff_isUnit_det b.val).mp b.isUnit).ne_zero
  rw [det_fin_two,z,mul_zero,sub_zero] at d
  refine ⟨b,u⁻¹,(mul_inv_cancel_right _ _).symm,?_,z,left_ne_zero_of_mul d,right_ne_zero_of_mul d⟩
  change integralGL O ((GeneralLinearGroup.map O.subtype C)⁻¹)
  rw [← map_inv]
  constructor
  · exact fun r s => ((C⁻¹).val r s).property
  · exact fun r s => ((C⁻¹).inv r s).property

theorem BorelTest.separates (T : BorelTest i σ)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (split : ∀ g : A, ∃ m : GL (Fin 2) P, ∃ a : A,
      g = i m * a ∧ ∀ h, Commute a (i h))
    {x : X} (fix : ∀ c, integralGL O c → σ (i c) x = x)
    (away : ∀ a, (∀ h, Commute a (i h)) → T.f (σ a x) = 0) : x = 0 := by
  apply detects T.nz irr
  intro g
  obtain ⟨m,a,rfl,comm⟩ := split g
  obtain ⟨b,c,e,hc,z,d₀,d₁⟩ := upper_decomposition val m
  rw [e,map_mul i,mul_assoc,← (comm c).eq,map_mul,LinearEquiv.mul_apply,
    map_mul,LinearEquiv.mul_apply,fix c hc,
    T.upper b (Units.mk0 _ d₀) (Units.mk0 _ d₁) z rfl rfl,away a comm,mul_zero]

end
end ACSP.ClassSet.Neighbor
