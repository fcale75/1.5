import ACSP.CompactSpectrum

/-!
# Transport of the coefficient formulas

Moving the local copy of SL₂ by a determinant-one matrix just
changes the evaluation map by an invertible linear map. This keeps
track of the shear action on the whole span of the translates.
-/
namespace ACSP.Balls
open ClassSet
noncomputable section
variable {T G X V k : Type} [Group T] [Group G] [Field k]
    [AddCommGroup V] [Module k V] {i : G →* T} {R : G → X → k} {b : T → k}

def coefficientsSpace (i : G →* T) (R : G → X → k) : Submodule k (T → k) where
  carrier := {b | Coeff i R b}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro b c ⟨A,ha⟩ ⟨B,hb⟩
    exact ⟨A+B,fun g t => congrArg₂ (· + ·) (ha g t) (hb g t)⟩
  smul_mem' := by
    rintro a b ⟨A,ha⟩
    exact ⟨a • A,fun g t => congrArg (a • ·) (ha g t)⟩

theorem Coeff.translate (h : Coeff i R b) (s : T) (comm : ∀ g, Commute (i g) s) :
    Coeff i R (right k s b) := by
  obtain ⟨L,hl⟩ := h
  refine ⟨(right k s).toLinearMap.comp L,fun g t => ?_⟩
  change L (R g) (t*s) = b (t*i g*s)
  rw [hl,mul_assoc,← (comm g).eq,← mul_assoc]

theorem Coeff.transport (h : Coeff i R b) (θ : T ≃* T) (p : G → G)
    (comm : ∀ g, θ (i g) = i (p g)) (α : k ≃+* k) :
    Coeff i (fun g x => α (R (p g) x)) (fun t => α (b (θ t))) := by
  obtain ⟨L,hl⟩ := h
  let M : (X → k) →ₗ[k] T → k := {
    toFun f t := α (L (fun x => α.symm (f x)) (θ t))
    map_add' := by
      intro f l
      funext t
      simp only [Pi.add_apply,map_add]
      rw [show (fun x => α.symm (f x) + α.symm (l x)) =
        (fun x => α.symm (f x)) + (fun x => α.symm (l x)) from rfl,map_add,Pi.add_apply,map_add]
    map_smul' := by
      intro a f
      funext t
      simp only [Pi.smul_apply,smul_eq_mul,map_mul]
      rw [show (fun x => α.symm a * α.symm (f x)) = α.symm a • (fun x => α.symm (f x))
        from rfl,map_smul,Pi.smul_apply,smul_eq_mul,map_mul,RingEquiv.apply_symm_apply]
      rfl }
  refine ⟨M,fun g t => ?_⟩
  change α (L (fun x => α.symm (α (R (p g) x))) (θ t)) = _
  simp only [α.symm_apply_apply,hl,map_mul,comm]

theorem transported {ω : G →* V ≃ₗ[k] V} {v : V} (h : b ∈ relations i ω v)
    (ev : V →ₗ[k] X → k) (inj : Function.Injective ev) (θ : T ≃* T) (p : G → G)
    (comm : ∀ g, θ (i g) = i (p g)) (α : k ≃+* k) (u : G) :
    Coeff i (fun g x => α (ev (ω (u*p g) v) x)) (fun t => α (b (θ t))) := by
  have h' := coefficients h (ev.comp (ω u).toLinearMap) (inj.comp (ω u).injective)
  simp only [map_mul,LinearEquiv.mul_apply]
  exact h'.transport θ p comm α

end
end ACSP.Balls
