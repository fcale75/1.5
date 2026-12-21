import ACSP.SimilitudeOrders
import ACSP.SmoothCenter

/-!
# Invariants of the full principal groups are exact

Apply finite averaging to one preimage at a time. In degree one
this will be used both for cocycles lifting classes and for functions
whose coboundary is fixed.
-/
namespace ACSP.Picard.Sim
open Frequency
noncomputable section
variable {I k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {t : ℕ} [Fact t.Prime]
    {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V}

theorem lift_full (tk : (t:k) ≠ 0) (q : ℕ) (sm : Smooth ρ) (p : V →ₗ[k] W)
    (x : V) (fix : ∀ g ∈ fullLevel t I q, p (ρ g x) = p x) :
    ∃ y, p y = p x ∧ ∀ g ∈ fullLevel t I q, ρ g y = y := by
  let D := fullLevel t I q
  let _ : CompactSpace D := full_compact q
  let _ : TotallyDisconnectedSpace D := full_disconnected
  have order (N : OpenNormalSubgroup D) :
      (Nat.card (D ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0 :=
    full_index tk _ N.toOpenSubgroup.isOpen
  have fin : FiniteOrbit (ρ.comp D.subtype) 1 x :=
    finite_of_smooth ((sm x).comp_continuous continuous_subtype_val)
      (IsLocallyConstant.const 1) order
  obtain ⟨y,hy,eq⟩ := average _ _ fin
  have on (a : D) (v : V) : twist (ρ.comp D.subtype) 1 a v = ρ a.val v := by
    simp [twist]
  have e := eq p.ker (fun a => by
    rw [on,LinearMap.mem_ker,map_sub,fix _ a.property,sub_self])
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at e
  refine ⟨y,e,fun g hg => ?_⟩
  simpa using hy ⟨g,hg⟩

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {μ : G →* V ≃ₗ[k] V}

theorem smooth_of_fixed {v : V} {U : Subgroup G}
    (op : IsOpen (U : Set G)) (fix : ∀ g ∈ U, μ g v = v) :
    IsLocallyConstant (fun g => μ g v) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ct : Continuous (fun h : G => g⁻¹ * h) := continuous_const.mul continuous_id
  filter_upwards [(op.preimage ct).eventually_mem (show g ∈ (fun h => g⁻¹ * h) ⁻¹'
    (U : Set G) by change g⁻¹ * g ∈ U; rw [inv_mul_cancel]; exact U.one_mem)] with h hh
  have eq := fix (g⁻¹*h) hh
  calc
    μ h v = μ g (μ (g⁻¹*h) v) := by
      rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left]
    _ = μ g v := by rw [eq]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
def onClasses (μ : G →* V ≃ₗ[k] V) (B : Submodule k V)
    (stable : ∀ g x, x ∈ B → μ g x ∈ B) : G →* (V ⧸ B) ≃ₗ[k] (V ⧸ B) := by
  let a := fun g => B.mapQ B (μ g).toLinearMap (fun x hx => stable g x hx)
  have one : a 1 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := B.mkQ_surjective x
    change B.mkQ (μ 1 v) = B.mkQ v
    rw [map_one]
    rfl
  have mul (g h) : (a g).comp (a h) = a (g*h) := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := B.mkQ_surjective x
    change B.mkQ (μ g (μ h v)) = B.mkQ (μ (g*h) v)
    rw [map_mul,LinearEquiv.mul_apply]
  exact {
    toFun := fun g => LinearEquiv.ofLinearMap (a g) (a g⁻¹)
      (by rw [mul,mul_inv_cancel,one]) (by rw [mul,inv_mul_cancel,one])
    map_one' := LinearEquiv.ext (fun x => LinearMap.congr_fun one x)
    map_mul' := fun g h => LinearEquiv.ext (fun x => LinearMap.congr_fun (mul g h).symm x) }

end

end
end ACSP.Picard.Sim

