import ACSP.SimFixed
import ACSP.SurfaceDeterminant

/-!
# Principal level with the multiplier included

The local calculation uses invariants under the matrix factors.
At finite geometric level the multiplier also lies in a principal
subgroup. Averaging a retraction over the finite special linear
quotient lets us use precisely these smaller spaces of invariants.
-/
namespace ACSP.Picard.Sim
open Matrix
noncomputable section
variable {k X L : Type} [Field k] [AddCommGroup X] [Module k X] [Group L]

theorem averaged_retraction [Finite L] (unit : (Nat.card L : k) ≠ 0)
    (a : L →* X ≃ₗ[k] X) (S : Submodule k X)
    (stable : ∀ g : L, ∀ x ∈ S, a g x ∈ S) :
    ∃ r : X →ₗ[k] S, (∀ x : S, r x.val = x) ∧
      ∀ g x, (r (a g x)).val = a g (r x).val := by
  have resp (g : L) (x y : X) (h : S.mkQ x = S.mkQ y) :
      S.mkQ (a g x) = S.mkQ (a g y) := by
    rw [← sub_eq_zero,← map_sub,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (stable g _
      ((Submodule.Quotient.mk_eq_zero S).mp (by change S.mkQ (x - y) = 0; rw [map_sub,h,sub_self])))
  obtain ⟨s,sec,eq⟩ := averaged_section unit a S.mkQ S.mkQ_surjective resp
  let p := (LinearMap.id : X →ₗ[k] X) - s.comp S.mkQ
  have form (x : X) : p x = x - s (S.mkQ x) := rfl
  have mem (x : X) : p x ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (p x) = 0
    rw [form,map_sub,sec,sub_self]
  refine ⟨p.codRestrict S mem,fun x => Subtype.ext ?_,?_⟩
  · change p x.val = x.val
    have zero : S.mkQ x.val = 0 := (Submodule.Quotient.mk_eq_zero S).mpr x.property
    rw [form,zero,map_zero,sub_zero]
  intro g x
  change p (a g x) = a g (p x)
  rw [form,form,map_sub,eq]

variable {I V : Type} [AddCommGroup V] [Module k V] {t : ℕ} [Fact t.Prime]
    (q : ℕ) (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)

def fullFixed : Submodule k (fixed q ρ) where
  carrier := {x | ∀ g, Deep q g → ρ g x.val = x.val}
  zero_mem' _ _ := map_zero _
  add_mem' := by
    intro x y hx hy g hg
    change ρ g (x.val + y.val) = _
    rw [map_add,hx g hg,hy g hg]; rfl
  smul_mem' := by
    intro c x hx g hg
    change ρ g (c • x.val) = _
    rw [map_smul,hx g hg]; rfl

theorem full_stable (h : J t I q) (v : fixed q ρ) (hv : v ∈ fullFixed q ρ) :
    act q ρ h v ∈ fullFixed q ρ := by
  let z := inclusion t I q h
  intro g hg
  have level : Deep q (z⁻¹ * g * z) :=
    ⟨by simpa [z,inclusion] using hg.1,
      (normal_next h ((1,g.2) : GroupAt ℚ_[t] I) ⟨rfl,hg.2⟩).2⟩
  have e := hv _ level
  change ρ g (ρ z v.val) = ρ z v.val
  calc
    _ = ρ z (ρ (z⁻¹ * g * z) v.val) := by
      rw [← LinearEquiv.mul_apply,← map_mul,← LinearEquiv.mul_apply,← map_mul,
        ← mul_assoc z,mul_inv_cancel_left]
    _ = _ := by rw [e]

theorem multiplier_projection [Finite I] (tk : (t:k) ≠ 0) :
    ∃ r : fixed q ρ →ₗ[k] fullFixed q ρ, (∀ v : fullFixed q ρ, r v.val = v) ∧
      ∀ h v, (r (act q ρ h v)).val = act q ρ h (r v).val := by
  obtain ⟨G,_,_,π,a,surj,unit,agree⟩ := finite_action q ρ tk
  have stab (g : G) (v : fixed q ρ) (hv : v ∈ fullFixed q ρ) :
      a g v ∈ fullFixed q ρ := by
    obtain ⟨h,rfl⟩ := surj g
    rw [agree]
    exact full_stable q ρ h v hv
  obtain ⟨r,sec,eq⟩ := averaged_retraction unit a (fullFixed q ρ) stab
  exact ⟨r,sec,fun h v => by rw [← agree]; exact eq (π h) v⟩

end
end ACSP.Picard.Sim
