import ACSP.SpectralEquivalence
import ACSP.SimilarForms
import ACSP.AmbientCosets

/-!
# The spectral comparison depends only on the rational similarity class

Conjugate the ambient group away from t. Restricting to sufficiently
small levels allows the integral conditions in both bases at once.
-/
namespace ACSP.Picard.Sim.Away
open Matrix NumberField Shear Topology
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] {t : ℕ}
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) (T : Subgroup G)

theorem conj_closed (cl : IsClosed (T : Set G)) :
    IsClosed (T.map (MulAut.conj g).toMonoidHom : Set G) := by
  rw [Subgroup.map_equiv_eq_comap_symm']
  exact cl.preimage ((continuous_const.mul continuous_id).mul continuous_const :
    Continuous fun x : G => g⁻¹ * x * g)

def conjEquiv : T ≃ₜ* T.map (MulAut.conj g).toMonoidHom where
  toMulEquiv := (MulAut.conj g).subgroupMap T
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const :
    Continuous fun x : T => g * x.val * g⁻¹).subtype_mk _
  continuous_invFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const :
    Continuous fun x : T.map (MulAut.conj g).toMonoidHom => g⁻¹ * x.val * g).subtype_mk _

end

variable {H H' : Mat (QuadraticAlgebra F a 0)} {c : QuadraticAlgebra F a 0}
    (A : GL (Fin 3) (QuadraticAlgebra F a 0))

theorem Ambient.transport [Fact t.Prime] {k I : Type} [Field k]
    (D : Ambient t H) (D' : Ambient t H') {σ : I → QuadraticAlgebra F a 0 →+* ℚ_[t]} (i : I)
    (h : D.spectral k σ) (e : GU H ≃* GU H') (v : D.T ≃ₜ* D'.T)
    (away : ∀ γ, v (D.diag γ) = D'.diag (e γ))
    (a₀ : GroupAt ℚ_[t] I) (loc : ∀ γ, atSplit σ (fun _ => 1) (e γ).val * a₀ =
      a₀ * atSplit σ (fun _ => 1) γ.val) : D'.spectral k σ := by
  obtain ⟨V,hV⟩ := h
  refine ⟨OpenSubgroup.comap v.symm.toMulEquiv.toMonoidHom v.symm.continuous
    (D.base ⊓ V),?_⟩
  intro U hu
  let W := OpenSubgroup.comap v.toMulEquiv.toMonoidHom v.continuous U
  have le : W ≤ D.base ⊓ V := by
    intro x hx
    have m : v.symm (v x) ∈ D.base ⊓ V := (hu (show v x ∈ U from hx)).2
    rwa [v.symm_apply_apply] at m
  obtain ⟨s⟩ := hV W le
  exact Cosets.spectral_equiv (δ' := D'.diag) (δ := D.diag) (r := atSplit σ (fun _ => 1))
    e v.toMulEquiv U.toSubgroup
    away a₀ loc s (Cosets.free_split _ _ _ _ i)

set_option maxHeartbeats 280000 in
theorem Ambient.similar [Fact t.Prime] {k I : Type} [Field k]
    (nc : c ≠ 0) (eq : pullForm («E» := E) A H' = c • H)
    (D : Ambient t H) {σ : I → QuadraticAlgebra F a 0 →+* ℚ_[t]} (i : I)
    (h : D.spectral k σ) : ∃ D' : Ambient t H', D'.spectral k σ := by
  let e := guEquiv A nc eq
  let b : Pairs E := (1,A)
  let g := points t a b
  have away (γ : GU H) : points t a (e γ).val = MulAut.conj g (points t a γ.val) := by
    rw [show (e γ).val = MulAut.conj b γ.val from rfl,MulAut.conj_apply,
      MulAut.conj_apply,map_mul,map_mul,map_inv]
  let D' : Ambient t H' := {
    T := D.T.map (MulAut.conj g).toMonoidHom
    cl := conj_closed _ _ D.cl
    mem := by
      intro x
      obtain ⟨y,rfl⟩ := e.surjective x
      exact ⟨_,D.mem y,(away y).symm⟩ }
  let v : D.T ≃ₜ* D'.T := conjEquiv g D.T
  let r := atSplit σ (fun _ => 1)
  refine ⟨D',D.transport D' i h e v (fun γ => Subtype.ext (away γ).symm) (r b) ?_⟩
  intro γ
  change r (MulAut.conj b γ.val) * r b = r b * r γ.val
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,inv_mul_cancel_right]

end
end ACSP.Picard.Sim.Away
