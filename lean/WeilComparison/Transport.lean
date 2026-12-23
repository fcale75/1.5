import Phase

/-! # Transporting locally constant functions across an abstract field isomorphism -/
namespace ACSP.Sp.Parameter.ClassicalModel
open Matrix Weil
noncomputable section

variable {I J' P E L : Type} [Field E] [Field L]
    [TopologicalSpace P] (e : I ≃ J') (ι : E ≃+* L)

def position : (J' → P) ≃ₜ (I → P) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _

def transport (f : Test E I P) : Test L J' P :=
  ⟨fun x => ι (f.val (x ∘ e)),
    (f.property.1.comp ι).comp_continuous (position (P := P) e).continuous,
    by
      have eq : Function.support (fun x : J' → P => ι (f.val (x ∘ e))) =
          (position e) ⁻¹' Function.support f.val := by
        ext x
        simp [Function.mem_support, position]
      rw [eq]
      exact (position e).isCompact_preimage.mpr f.property.2⟩

local instance forwardPair (j : E ≃+* L) :
    RingHomInvPair j.toRingHom j.symm.toRingHom := RingHomInvPair.of_ringEquiv j
local instance reversePair (j : E ≃+* L) :
    RingHomInvPair j.symm.toRingHom j.toRingHom := RingHomInvPair.of_ringEquiv_symm j

def transportEquiv : Test E I P ≃ₛₗ[ι.toRingHom] Test L J' P where
  toFun := transport e ι
  invFun := transport e.symm ι.symm
  left_inv f := by
    apply Subtype.ext
    funext x
    change ι.symm (ι (f.val ((x ∘ e.symm) ∘ e))) = f.val x
    simp [Function.comp_assoc]
  right_inv f := by
    apply Subtype.ext
    funext x
    change ι (ι.symm (f.val ((x ∘ e) ∘ e.symm))) = f.val x
    simp [Function.comp_assoc]
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact map_add ι (f.val (x ∘ e)) (g.val (x ∘ e))
  map_smul' a f := by
    apply Subtype.ext
    funext x
    exact map_mul ι a (f.val (x ∘ e))

section
variable {X Y : Type} [AddCommGroup X] [Module E X] [AddCommGroup Y] [Module L Y]
    {ι : E ≃+* L} (b : X ≃ₛₗ[ι.toRingHom] Y)

def back : (Y ≃ₗ[L] Y) →* (X ≃ₗ[E] X) where
  toFun g := (b.trans g).trans b.symm
  map_one' := by ext x; exact b.symm_apply_apply x
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    change b.symm (g (h (b x))) = b.symm (g (b (b.symm (h (b x)))))
    rw [b.apply_symm_apply]

theorem back_apply (g : Y ≃ₗ[L] Y) (x : X) :
    b (back b g x) = g (b x) := b.apply_symm_apply _

end

section
variable {K : Type} [NontriviallyNormedField K] (ι : E ≃+* ℂ)
    {χ : Multiplicative K →* Eˣ}

def character (χ : Multiplicative K →* Eˣ) : AddChar K ℂ where
  toFun t := ι (χ (.ofAdd t)).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [ofAdd_add]

theorem character_norm {p : ℕ} (pos : 0 < p) (decay : ‖(p:K)‖ < 1)
    (lc : IsLocallyConstant (fun a : K => χ (.ofAdd a))) (t : K) :
    ‖character ι χ t‖ = 1 := by
  obtain ⟨n,h⟩ := power decay lc t
  apply IsOfFinOrder.norm_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p^n, pow_pos pos _, ?_⟩
  change ι (χ (.ofAdd t)).val ^ (p ^ n) = 1
  rw [← map_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, map_one]

theorem character_ne (nt : ∃ t, χ (.ofAdd t) ≠ 1) : ∃ t, character ι χ t ≠ 1 := by
  obtain ⟨t,h⟩ := nt
  refine ⟨t, fun ht => h (Units.ext (ι.injective ?_))⟩
  rw [Units.val_one, map_one]
  exact ht

theorem character_continuous (lc : IsLocallyConstant (fun a : K => χ (.ofAdd a))) :
    Continuous (fun t => character ι χ t) :=
  (lc.comp (fun u => ι u.val)).continuous

end
end
end ACSP.Sp.Parameter.ClassicalModel
